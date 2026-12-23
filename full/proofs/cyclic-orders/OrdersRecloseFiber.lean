import OrdersRecloseOffsets

/-! Fix the second label before taking the
frequency bound. Offsets are allowed to depend arbitrarily
on this fixed label and on the chosen probe. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Gowers
open NearFour.Exact (center center_circle center_unique chi_center_le)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {D : ZMod p → Prop} {S : Finset (ZMod p)}
variable {I X : Type} {U : Set X} {r : ℕ} {T : ZMod p × ZMod p → Prop}


def screen (U : Set X) (a : X → ZMod p) (c : X → ZMod p → ℝ)
    (v : ZMod p × ZMod p) :=
  ∀ x ∈ U, ∃ m : ℤ, |center (a x*v.1) + c x v.2 - m| ≤ 1/64

theorem fiber_rare (a : X → ZMod p) (c : X → ZMod p → ℝ)
    (hs : 2^(n+2) ≤ S.card) (ha : ∀ u ∈ S, ∃ x ∈ U, a x = u)
    (h : ∀ z, T z → screen U a c z) : pr T ≤ eps n := by
  rw [Cube.pr_pair_rev (fun x y => T (x,y))]
  refine Law.avg_of_le _ (fun y _ => cluster_rare ?_ hs)
  intro u hu
  obtain ⟨x,hx,rfl⟩ := ha u hu
  exact ⟨c x y,fun t ht => h (t,y) ht x hx⟩

theorem family_rare [Fintype I] (hI : Fintype.card I ≤ 2^r)
    (A : I → Finset (ZMod p)) (a : I → X → ZMod p) (c : I → X → ZMod p → ℝ)
    (ha : ∀ i, ∀ u ∈ A i, ∃ x ∈ U, a i x = u)
    (h : ∀ z, T z → ∃ i, 2^(r+n+2) ≤ (A i).card ∧ screen U (a i) (c i) z) :
    pr T ≤ eps n := by
  let P := fun i z => 2^(r+n+2) ≤ (A i).card ∧ screen U (a i) (c i) z
  have hh (i) : pr (P i) ≤ eps (r+n) := by
    by_cases hi : 2^(r+n+2) ≤ (A i).card
    · exact fiber_rare (a i) (c i) hi (ha i) (fun _ hz => hz.2)
    simp [P,hi,pr,Law.probability,(eps_pos _).le]
  refine (Cube.pr_mono (Q:=fun z => ∃ i, P i z) h).trans ((Cube.pr_union_bound hh).trans ?_)
  rw [Counting.size,eps,eps,pow_add]
  have he : (Fintype.card I:ℝ) ≤ 2^r := by exact_mod_cast hI
  field_simp
  exact he

#print axioms fiber_rare
#print axioms family_rare

end Cyclic.Orders.Joint.Reclose
end
