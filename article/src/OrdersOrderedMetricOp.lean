import OrdersOrderedMetricBasic

/-! An ordered difference operation. At each node the prototype depends
only on the tag of the current input. The next operation may depend on
that input, and the residual tag budget doubles after subtraction. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Cut
variable {T : ℕ → Type}

structure Anchor (H : Type) (n : ℕ) where
  key : H → Ordered.Idx n
  pick : Ordered.Idx n → H

def Anchor.ref (a : Anchor H n) (t : H) := a.pick (a.key t)

def Op (H : Type) (T : ℕ → Type) : ℕ → ℕ → Type
  | 0, n => T n
  | m+1, n => Anchor H n × (H → Op H T m (n+n))

abbrev Leaf (T : ℕ → Type) (V : Type) := ∀ n, T n → V → V
variable [AddCommGroup V] [AddCommGroup U]

def run (f : Leaf T V) : {m n : ℕ} → Op H T m n → Row m H V → Row m H V
  | 0, n, a, F => fun _ => f n a (F Fin.elim0)
  | m+1, n, a, F => glue (fun t => run (m := m) (n := n+n) f (a.2 t)
      (slice F t - slice F (a.1.ref t)))

theorem run_slice (f : Leaf T V) (a : Op H T (m+1) n) (F : Row (m+1) H V) (t : H) :
    slice (run f a F) t = run f (a.2 t) (slice F t - slice F (a.1.ref t)) := by
  rw [run,slice_glue]

omit [AddCommGroup V] in
theorem extSlice {F G : Row (m+1) H V} (h : ∀ t, slice F t = slice G t) : F = G := by
  funext p
  simpa only [slice,Fin.cons_self_tail] using congrFun (h (p 0)) (Fin.tail p)

theorem run_map (f : Leaf T V) (g : Leaf T U) (L : V → U)
    (hL : ∀ x y, L (x-y) = L x-L y)
    (h : ∀ n a v, L (f n a v) = g n a (L v)) (a : Op H T m n) (F : Row m H V) :
    (fun p => L (run f a F p)) = run g a (fun p => L (F p)) := by
  induction m generalizing n with
  | zero => funext p; exact h n a (F Fin.elim0)
  | succ m ih =>
    apply extSlice
    intro t
    change (fun p => L (slice (run f a F) t p)) = _
    rw [run_slice,run_slice,ih]
    simp only [Pi.sub_apply,hL]
    rfl

theorem run_sub (f : Leaf T V) (h : ∀ n a u v, f n a (u-v) = f n a u - f n a v)
    (a : Op H T m n) (F G : Row m H V) : run f a (F-G) = run f a F - run f a G := by
  induction m generalizing n with
  | zero => funext p; exact h n a (F Fin.elim0) (G Fin.elim0)
  | succ m ih =>
    apply extSlice
    intro t
    change slice _ t = slice (run f a F) t - slice (run f a G) t
    rw [run_slice,run_slice,run_slice]
    change run f (a.2 t) (slice F t - slice G t - (slice F _ - slice G _)) = _
    rw [sub_sub_sub_comm,ih]

theorem run_size (f : Leaf T V) (P : ℕ → V → Prop)
    (ps : ∀ k u v, P k u → P k v → P (k+k) (u-v))
    (h : ∀ k n a u, P k u → P (j*k) (f n a u))
    (a : Op H T m n) {F : Row m H V} (hf : ∀ p, P l (F p)) :
    ∀ p, P (j*2^m*l) (run f a F p) := by
  induction m generalizing n l with
  | zero => intro p;rw [run,pow_zero,mul_one];exact h _ _ _ _ (hf _)
  | succ m ih =>
    intro p
    have h' := ih (a.2 (p 0)) (F := slice F (p 0) - slice F (a.1.ref (p 0)))
      (fun _ => ps l _ _ (hf _) (hf _)) (Fin.tail p)
    rw [show j*2^(m+1)*l = j*2^m*(l+l) by ring,run]
    exact h'

theorem run_kill [Nonempty H] (f : Leaf T V) (P : ℕ → V → Prop)
    (ps : ∀ k u v, P k u → P k v → P (k+k) (u-v))
    (h : ∀ n u, P n u → ∃ a : T n, f n a u = 0)
    {F : Row m H V} (hf : PrefixErr m n (P n) F) : ∃ a : Op H T m n, run f a F = 0 := by
  induction m generalizing n with
  | zero =>
    obtain ⟨a,ha⟩ := h n (F Fin.elim0) hf
    exact ⟨a,funext fun _ => ha⟩
  | succ m ih =>
    obtain ⟨Q,hq⟩ := hf
    choose k hk using hq
    let b : Anchor H n := ⟨k,Function.invFun k⟩
    have hv (t) : PrefixErr m (n+n) (P (n+n)) (slice F t - slice F (b.ref t)) := by
      have h' := PrefixErr.combine (hk t) (hk (b.ref t)) le_rfl (· - ·)
        (by intro a b c d;dsimp only;abel) (ps n)
      rw [show k (b.ref t) = k t from Function.invFun_eq ⟨t,rfl⟩] at h'
      change PrefixErr m (n+n) (P (n+n))
        (slice F t - Q (k t) - (slice F (b.ref t) - Q (k t))) at h'
      rwa [sub_sub_sub_cancel_right] at h'
    choose g hg using fun t => ih (hv t)
    refine ⟨(b,g),extSlice (fun t => ?_)⟩
    exact (run_slice (m := m) (n := n) f (b,g) F t).trans (hg t)

theorem run_discard (f : Leaf T V) (P : ℕ → V → Prop)
    (h : ∀ n a u, P (j*n) (u - f n a u))
    (a : Op H T m n) (F : Row m H V) (hj : 1 ≤ j) :
    PrefixErr m (j*2^m*n) (P (j*2^m*n)) (F - run f a F) := by
  induction m generalizing n with
  | zero => rw [pow_zero,mul_one];exact h n a _
  | succ m ih =>
    let l := j*2^(m+1)*n
    have hl : n ≤ l := Nat.le_mul_of_pos_left _ (by positivity)
    let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
    have hi : Function.Injective e := Fin.castLE_injective _
    refine ⟨fun i => slice F (a.1.pick (Function.invFun e i)),fun t =>
      ⟨e (a.1.key t),?_⟩⟩
    change PrefixErr m l (P l) (slice F t - slice (run f a F) t -
      slice F (a.1.pick (Function.invFun e (e (a.1.key t)))))
    rw [run_slice,Function.leftInverse_invFun hi _,sub_right_comm]
    have ht := ih (a.2 t) (slice F t - slice F (a.1.ref t))
    rw [show l = j*2^m*(n+n) by unfold l;ring]
    exact ht

end Cut
end Cyclic.Orders.Coefficients
end
