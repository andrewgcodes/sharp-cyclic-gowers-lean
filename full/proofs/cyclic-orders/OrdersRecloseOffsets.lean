import OrdersRecloseBias

/-! One arbitrary real offset is allowed per
frequency. Subtracting a single solution removes all offsets
without introducing a union over their values. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Gowers
open NearFour.Exact (center center_circle center_unique chi_center_le)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {D : ZMod p → Prop} {S : Finset (ZMod p)}


def clustered (D : ZMod p → Prop) (a : ZMod p) :=
  ∃ r : ℝ, ∀ x, D x → ∃ m : ℤ, |center (a*x) + r - m| ≤ 1/64

lemma clustered.shift {a : ZMod p} (h : clustered D a) {x y : ZMod p}
    (hx : D x) (hy : D y) : |center (a*(x-y))| ≤ 1/32 := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨m,hm⟩ := hr x hx
  obtain ⟨n,hn⟩ := hr y hy
  let t := center (a*x) - center (a*y) - ((m-n:ℤ):ℝ)
  have ht : |t| ≤ 1/32 := by
    unfold t
    rw [Int.cast_sub]
    rw [abs_le] at hm hn ⊢
    constructor <;> linarith
  have he : ZMod.toAddCircle (a*(x-y)) = (t:UnitAddCircle) := by
    have hi : (((m-n:ℤ):ℝ):UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨m-n,by rw [zsmul_eq_mul,mul_one]⟩
    unfold t
    rw [mul_sub,map_sub,AddCircle.coe_sub,hi,sub_zero,
      AddCircle.coe_sub,center_circle,center_circle]
  rw [center_unique he (ht.trans_lt (by norm_num))]
  exact ht

theorem cluster_mass (h : ∀ a ∈ S, clustered D a) :
    (S.card:ℝ) * pr D ≤ 4 := by
  by_cases hp : 0 < pr D
  · obtain ⟨y,hy⟩ := Cube.pr_exists hp
    rw [← Cube.pr_equiv (Equiv.addRight y) D]
    apply parseval_bound
    intro a ha x hx
    have hm := (h a ha).shift (x:=x+y) hx hy
    rwa [add_sub_cancel_right] at hm
  rw [le_antisymm (le_of_not_gt hp) (Cube.pr_range _).1]
  norm_num

lemma cluster_rare (h : ∀ a ∈ S, clustered D a)
    (hs : 2^(n+2) ≤ S.card) : pr D ≤ eps n := by
  have hm := (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^(n+2) ≤ S.card by exact_mod_cast hs) (Cube.pr_range D).1).trans (cluster_mass h)
  rw [pow_add] at hm
  rw [eps,le_div_iff₀ (by positivity)]
  linarith only [hm]

#print axioms clustered.shift
#print axioms cluster_mass
#print axioms cluster_rare

end Cyclic.Orders.Joint.Reclose
end
