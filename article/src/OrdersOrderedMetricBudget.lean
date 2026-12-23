import OrdersOrderedMetricReadout

/-! Regularity after a tag difference. Each new prototype combines
one old prototype and three tagged slices. Only suffix errors are
introduced by the remaining difference operations. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Cut
open Counting

variable [AddCommGroup V]
structure Budget (R : ℕ → ℕ → V → Prop) (Z : ℕ → V → Prop) : Prop where
  mono : ∀ {n j L K F}, R n L F → n ≤ j → L ≤ K → R j K F
  add : ∀ {n j L K F G}, R n L F → R j K G → R (n+j) (L+K) (F+G)
  sub : ∀ {n j L K F G}, R n L F → R j K G → R (n+j) (L+K) (F-G)
  err : Bounds Z

variable {R : ℕ → ℕ → V → Prop} {Z : ℕ → V → Prop}
theorem errors (z : Bounds Z) (m : ℕ) :
    Bounds (fun n => PrefixErr (H := H) m n (Z n)) where
  zero _ := PrefixErr.zero (z.zero _)
  mono h hj := liftErr h hj id (fun _ _ => rfl) (fun _ hu => z.mono hu hj)
  add h g := PrefixErr.combine h g le_rfl (· + ·) (by intro u v w x;dsimp only;abel)
    (fun _ _ => z.add)
  sub h g := PrefixErr.combine h g le_rfl (· - ·) (by intro u v w x;dsimp only;abel)
    (fun _ _ => z.sub)

variable [AddCommGroup H]
theorem Budget.extend (b : Budget R Z) (m : ℕ) :
    Budget (fun n L => PrefixOK (H := H) m n (R n L) (Z n))
      (fun n => PrefixErr m n (Z n)) where
  mono h hn hL := liftOK h hn id (fun _ _ => rfl) (fun _ hu => b.mono hu hn hL)
    (fun _ hu => b.err.mono hu hn)
  add h g := PrefixOK.combine h g le_rfl (· + ·) (by intro a b c d;dsimp only;abel)
    (fun _ _ => b.add) (fun _ _ => b.err.add)
  sub h g := PrefixOK.combine h g le_rfl (· - ·) (by intro a b c d;dsimp only;abel)
    (fun _ _ => b.sub) (fun _ _ => b.err.sub)
  err := errors b.err m

def First (R : ℕ → ℕ → V → Prop) (Z : ℕ → V → Prop) (n L : ℕ) (F : H → V) :=
  (∀ t, R n L (F t)) ∧ ∃ A : Ordered.Idx n → V, (∀ i, R n L (A i)) ∧
    ∀ t u, ∃ i, Z n (F t + F u - F (t+u) - A i)

theorem anchored (b : Budget R Z) (a : Anchor H n)
    {F G : H → V} (hF : First R Z n L F)
    (hG : ∀ t, R j K (G t)) (he : ∀ t, Z l (F t - F (a.ref t) - G t))
    (hj : 4*n ≤ j) (hk : 4*L ≤ K) (hz : n + l + l + l ≤ j) : First R Z j K G := by
  obtain ⟨hf,A,hA,h⟩ := hF
  have hsize : size (Ordered.Idx n × Ordered.Idx n × Ordered.Idx n × Ordered.Idx n) ≤ 2^j := by
    simp only [size_prod,idx_size',← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨d,hd⟩ := decode hsize
  refine ⟨hG,fun i => A (d i).1 - F (a.pick (d i).2.1) - F (a.pick (d i).2.2.1)
    + F (a.pick (d i).2.2.2),?_,fun t u => ?_⟩
  · exact fun i => b.mono (b.add (b.sub (b.sub (hA _) (hf _)) (hf _)) (hf _)) (by omega) (by omega)
  obtain ⟨i,hi⟩ := h t u
  obtain ⟨v,hv⟩ := hd (i,a.key t,a.key u,a.key (t+u))
  refine ⟨v,?_⟩
  simp only [hv]
  have hh := b.err.mono (b.err.add (b.err.sub (b.err.sub hi (he t)) (he u)) (he (t+u))) hz
  unfold Anchor.ref at hh
  convert hh using 1
  abel

variable {T : ℕ → Type}

theorem run_ok (b : Budget R Z) (f : Leaf T V)
    (hj : 1 ≤ j) (h : ∀ {n L} a u, R n L u → R (j*n) (j*L) (f n a u))
    (hd : ∀ n a u, Z (j*n) (u-f n a u))
    (a : Op H T m n) {F : Row m H V} (hf : PrefixOK m n (R n L) (Z n) F) :
    PrefixOK m (j*8^m*n) (R (j*8^m*n) (j*8^m*L)) (Z (j*8^m*n)) (run f a F) := by
  induction m generalizing n L with
  | zero =>
    rw [pow_zero,mul_one]
    exact h a _ hf
  | succ m ih =>
    have hb := b.extend (H := H) m
    have h0 : First (fun n L => PrefixOK (H := H) m n (R n L) (Z n))
        (fun n => PrefixErr m n (Z n)) n L (slice F) := hf
    have h1 : 1 ≤ j*8^m := Nat.mul_pos hj (by positivity)
    have le (x : ℕ) : x ≤ j*8^m*x := Nat.le_mul_of_pos_left x h1
    have eq (x : ℕ) : j*8^(m+1)*x = 8*(j*8^m*x) := by ring
    have eq2 (x : ℕ) : j*8^m*(x+x) = 2*(j*8^m*x) := by ring
    refine anchored hb a.1 (G := slice (run f a F)) h0 ?_
      (l := j*2^m*(n+n)) ?_ ?_ ?_ ?_
    · intro t
      rw [run_slice]
      refine hb.mono (ih (a.2 t) (hb.sub (h0.1 t) (h0.1 (a.1.ref t)))) ?_ ?_
      · rw [eq2,eq];omega
      · rw [eq2,eq];omega
    · intro t
      rw [run_slice]
      exact run_discard f Z hd (a.2 t) (slice F t - slice F (a.1.ref t)) hj
    · rw [eq];have := le n;omega
    · rw [eq];have := le L;omega
    · have hle := Nat.mul_le_mul_right (n+n)
        (Nat.mul_le_mul_left j (Nat.pow_le_pow_left (by decide : 2 ≤ 8) m))
      rw [eq2] at hle
      rw [eq]
      have := le n
      omega

end Cut
end Cyclic.Orders.Coefficients
end
