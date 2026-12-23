import OrdersNearFourDefs
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Iterated Cauchy–Davenport. For a set of density at least 2^{-n}
in a prime field of size at least 2^{n+1}, every element is a sum of
at most 2^{n+1} differences, all with one common second endpoint. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical Pointwise
set_option autoImplicit false

namespace Three
variable {p n : ℕ} [hp : Fact (Nat.Prime p)]

lemma reached (T : Finset (ZMod p)) (ht : 0 ∈ T)
    (R : ℕ → ZMod p → Prop) (hz : R 0 0)
    (hadd : ∀ l x y, R l x → y ∈ T → R (l+1) (x+y)) (l : ℕ) :
    ∃ U : Finset (ZMod p), 0 ∈ U ∧ min p (1+l*(T.card-1)) ≤ U.card ∧ ∀ x ∈ U, R l x := by
  induction l with
  | zero =>
    refine ⟨{0},by simp,by simp,?_⟩
    exact fun x hx => (mem_singleton.mp hx).symm ▸ hz
  | succ l ih =>
    obtain ⟨U,hu,hm,hr⟩ := ih
    refine ⟨U+T,mem_add.mpr ⟨0,hu,0,ht,zero_add _⟩,?_,?_⟩
    · have hc := ZMod.cauchy_davenport hp.out (s := U) (t := T) ⟨0,hu⟩ ⟨0,ht⟩
      have hpos : 0 < T.card := card_pos.mpr ⟨0,ht⟩
      rw [Nat.succ_mul]
      omega
    · intro z h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      exact hadd _ _ _ (hr _ hx) hy

theorem cover_induction (A : ZMod p → Prop) (h : eps n ≤ pr A) (hlarge : 2^(n+1) ≤ p)
    (R : ℕ → ZMod p → Prop) (hz : R 0 0)
    (hadd : ∀ l x y z, R l x → A y → A z → R (l+1) (x+(y-z))) (u : ZMod p) :
    R (2^(n+1)) u := by
  let E := univ.filter A
  have hsize : p ≤ 2^n*E.card := by
    rw [eps,Cube.le_pr,one_div,inv_mul_le_iff₀ (by positivity),Counting.size,ZMod.card] at h
    unfold Counting.num at h
    exact_mod_cast h
  have he : 2 ≤ E.card := by
    rw [pow_succ] at hlarge
    exact Nat.le_of_mul_le_mul_left (hlarge.trans hsize) (by positivity)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < E.card)
  let T := E.image fun x => x-a
  have ht : (0:ZMod p) ∈ T := mem_image.mpr ⟨a,ha,sub_self _⟩
  have hc : T.card = E.card := card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  have hmany : p ≤ 1+2^(n+1)*(T.card-1) := by
    rw [hc,pow_succ,mul_assoc]
    exact hsize.trans ((Nat.mul_le_mul_left _ (by omega : E.card ≤ 2*(E.card-1))).trans
      (Nat.le_add_left _ _))
  have ha' : ∀ l x y, R l x → y ∈ T → R (l+1) (x+y) := by
    intro l x y hx hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hadd _ _ z a hx (mem_filter.mp hz).2 (mem_filter.mp ha).2
  obtain ⟨U,_,hU,hR⟩ := reached T ht R hz ha' (2^(n+1))
  rw [min_eq_left hmany] at hU
  have hall : U = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,ZMod.card]; exact hU)
  exact hR u (by rw [hall]; exact mem_univ _)

#print axioms cover_induction
end Three
end Cyclic.Orders.NearFour
end
