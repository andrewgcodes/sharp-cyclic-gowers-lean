import OrdersOrderedMetricOp
import NetworkRankLift
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

def diffCost (m r : ℕ) := 8^(m+r+1)

namespace Cut
abbrev EndTag := fun _ : ℕ => Unit
def keep (V : Type) : Leaf EndTag V := fun _ _ x => x

abbrev Last (H : Type) (r n : ℕ) := Anchor H n × Op H EndTag r n
abbrev Split (H : Type) (m r n : ℕ) := Op H (Last H r) m n

variable [AddCommGroup V] [AddCommGroup U]

def axial (a : Anchor H n) (F : H → Row r H V) : Row r H (H → V) :=
  fun z x => F x z - F (a.ref x) z

def bottom (H V : Type) [AddCommGroup V] (r : ℕ) : Leaf (Last H r) (H → Row r H V) :=
  fun _ a F x z => run (keep (H → V)) a.2 (axial a.1 F) z x

def applyTo (a : Split H m r n) (F : Tab m r H V) : Tab m r H V := run (bottom H V r) a F

theorem bottom_sub (a : Last H r n) (F G : H → Row r H V) :
    bottom H V r n a (F-G) = bottom H V r n a F - bottom H V r n a G := by
  have ha : axial a.1 (F-G) = axial a.1 F - axial a.1 G := by
    funext z x
    simp only [axial,Pi.sub_apply]
    abel
  funext x z
  simp only [bottom,ha,run_sub _ (show ∀ k t u v, keep (H → V) k t (u-v) =
    keep (H → V) k t u - keep (H → V) k t v from fun _ _ _ _ => rfl),Pi.sub_apply]

theorem apply_sub (a : Split H m r n) (F G : Tab m r H V) :
    applyTo a (F-G) = applyTo a F - applyTo a G :=
  run_sub _ (fun _ => bottom_sub) a F G

theorem apply_map (a : Split H m r n) (L : V → U) (hl : ∀ x y, L (x-y) = L x - L y)
    (F : Tab m r H V) :
    (fun p x z => L (applyTo a F p x z)) = applyTo a (fun p x z => L (F p x z)) := by
  refine run_map _ _ (fun g x z => L (g x z)) (fun _ _ => funext fun _ => funext fun _ =>
    hl _ _) ?_ a F
  intro k t g
  have hh := run_map (keep (H → V)) (keep (H → U)) (fun v x => L (v x))
    (fun _ _ => funext fun _ => hl _ _) (fun _ _ _ => rfl) t.2 (axial t.1 g)
  funext x z
  simp only [axial,hl] at hh
  exact congrFun (congrFun hh z) x

theorem tail_discard (a : Op H EndTag r n) (F : Row r H V) :
    D r (2^r*n) (F - run (keep V) a F) := by
  have h := run_discard (keep V) (fun _ v => v = 0)
    (fun _ _ _ => sub_self _) a F (le_refl 1)
  rw [one_mul] at h
  exact h

theorem bottom_discard (a : Last H r n) (F : H → Row r H V) :
    BottomErr r (2^r*n) (F - bottom H V r n a F) := by
  let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n ≤ 2^r*n by exact Nat.le_mul_of_pos_left n (by positivity)))
  have hi : Function.Injective e := Fin.castLE_injective _
  refine ⟨fun i => F (a.1.pick (Function.invFun e i)),fun x => e (a.1.key x),?_⟩
  simp only [Function.leftInverse_invFun hi _,Pi.sub_apply]
  convert tail_discard a.2 (axial a.1 F) using 1
  funext z x
  exact sub_right_comm _ _ _

theorem discard (a : Split H m r n) (F : Tab m r H V) :
    E m r (2^r*2^m*n) (F-applyTo a F) :=
  run_discard (bottom H V r) (BottomErr r) (fun _ => bottom_discard) a F (Nat.one_le_pow _ _ (by decide))

theorem tail_kill [Nonempty H] {G : Row r H V} (hg : D r n G) :
    ∃ a : Op H EndTag r n, run (keep V) a G = 0 :=
  run_kill (keep V) (fun _ v => v = 0)
    (by rintro _ _ _ rfl rfl;exact sub_zero _) (fun _ _ h => ⟨(),h⟩) hg

theorem bottom_kill [Nonempty H] {G : H → Row r H V} (hg : BottomErr r n G) :
    ∃ a : Last H r n, bottom H V r n a G = 0 := by
  obtain ⟨P,k,hk⟩ := hg
  let b : Anchor H n := ⟨k,Function.invFun k⟩
  have h : D r n (axial b G) := by
    have hh : D r n (fun z x => (G x z - P (k x) z) - (G (b.ref x) z - P (k (b.ref x)) z)) :=
      liftErr hk le_rfl (fun f x => f x - f (b.ref x))
        (by intro f g;funext x;simp only [Pi.sub_apply];abel)
        (by rintro _ rfl;exact funext fun _ => sub_zero _)
    have he (x) : k (b.ref x) = k x := Function.invFun_eq ⟨x,rfl⟩
    simp only [he,sub_sub_sub_cancel_right] at hh
    exact hh
  obtain ⟨a,ha⟩ := tail_kill h
  refine ⟨(b,a),?_⟩
  funext x z
  exact congrFun (congrFun ha z) x

theorem kill [Nonempty H] {G : Tab m r H V} (hg : E m r n G) :
    ∃ a : Split H m r n, applyTo a G = 0 :=
  run_kill (bottom H V r) (BottomErr r)
    (fun _ _ _ hu hv => hu.sub hv) (fun _ _ => bottom_kill) hg

theorem point_bound (a : Split H m r n) (P : ℕ → V → Prop)
    (hp : ∀ k u v, P k u → P k v → P (k+k) (u-v))
    {F : Tab m r H V} (hf : ∀ p x z, P l (F p x z)) :
    ∀ p x z, P ((1*2^r*2)*2^m*l) (applyTo a F p x z) := by
  apply run_size (bottom H V r) (fun k f => ∀ x z, P k (f x z))
    (fun k _ _ hu hv x z => hp k _ _ (hu x z) (hv x z)) _ a hf
  intro k s b f h x z
  have h' := run_size (keep (H → V)) (fun k g => ∀ x, P k (g x))
    (fun k _ _ hu hv x => hp k _ _ (hu x) (hv x))
    (fun k _ _ _ hg => by rw [one_mul];exact hg) b.2
    (F := axial b.1 f) (l := k+k) (fun z x => hp _ _ _ (h _ z) (h _ z)) z x
  rw [show 1*2^r*2*k = 1*2^r*(k+k) by ring]
  exact h'

theorem scale_le (m r : ℕ) : 1*2^r*2*2^m ≤ diffCost m r := by
  unfold diffCost
  rw [one_mul,← pow_succ,← pow_add,show r+1+m = m+r+1 by omega]
  exact Nat.pow_le_pow_left (by decide) _

theorem discard' (a : Split H m r n) (F : Tab m r H V) :
    E m r (diffCost m r*n) (F-applyTo a F) := by
  have h := scale_le m r
  rw [one_mul] at h
  exact (discard a F).mono (Nat.mul_le_mul_right _ (le_trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))) h))

theorem near (a : Split H m r n) {C : Balls V} {F : Tab m r H V}
    (hf : ∀ p x z, C.near l (F p x z)) :
    ∀ p x z, C.near (diffCost m r*l) (applyTo a F p x z) :=
  fun p x z => C.mono (Nat.mul_le_mul_right _ (scale_le m r))
    (point_bound a C.near (fun _ _ _ => C.minus) hf p x z)

end Cut
end Cyclic.Orders.Coefficients
end
