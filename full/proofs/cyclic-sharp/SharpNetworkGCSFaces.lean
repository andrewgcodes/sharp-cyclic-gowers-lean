import SharpNetworkGCSDefs

/-! Each parallel face is genuinely periodic in its base variable.
The cancellation argument uses neither a bound on B nor a choice of
lattice representatives for the directions. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

variable {F : Family d} {θ : Phases d}

namespace Reflection

lemma directions (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ k ∧ (univ.erase i : Corner) = {j,k} := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide⟩

lemma square (F : Family d) (h : Fin 3 → Vec d) (x : Vec d) {i j k : Fin 3}
    (hne : j ≠ k) (he : (univ.erase i : Corner) = {j,k}) :
    Gowers.face i F h x = (F ∅ x * conj (F {k} (x+h k))) *
      (conj (F {j} (x+h j)) * F {j,k} (x+h j+h k)) := by
  have hj : j ∉ ({k} : Corner) := by simpa using hne
  have hp : ({k} : Corner).powerset = {∅,{k}} := by ext; simp [Finset.subset_singleton_iff]
  have h₀ : (∅:Corner) ≠ {k} := by simp
  rw [Gowers.face,he,prod_powerset_insert hj,hp,prod_pair h₀,prod_pair h₀]
  simp only [insert_empty_eq,card_empty,card_singleton,
    card_pair hne,Gowers.vertex,sum_empty,add_zero,sum_singleton,sum_pair hne,← add_assoc]
  simp [Gowers.twist]

lemma phase_cancel (a b c e : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (he : a*e = c*b) :
    a * conj b * (conj c * e) = 1 := by
  calc
    _ = conj b * conj c * (a*e) := by ring
    _ = conj b * b * (conj c * c) := by rw [he]; ring
    _ = _ := by rw [unit_cancel hb,unit_cancel hc,mul_one]

lemma changes (a b c e A B C D : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (he : a*e = c*b) :
    (a*A * conj (b*B)) * (conj (c*C) * (e*D)) = A * conj B * (conj C * D) := by
  rw [map_mul,map_mul]
  calc
    _ = a * conj b * (conj c * e) * (A * conj B * (conj C * D)) := by ring
    _ = _ := by rw [phase_cancel _ _ _ _ hb hc he,one_mul]

end Reflection
open Reflection

theorem Mixed.face_periodic (hm : Mixed B θ F) (i : Fin 3) (h : Fin 3 → Vec d) :
    Periodic (Gowers.face i F h) := by
  obtain ⟨j,k,hn,he⟩ := directions i
  intro x n
  rw [square F h _ hn he,square F h _ hn he,
    add_right_comm x (castZ n) (h k),add_right_comm x (castZ n) (h j),
    add_right_comm (x+h j) (castZ n) (h k),hm.shift _ _ _,hm.shift _ _ _,
    hm.shift _ _ _,hm.shift _ _ _]
  apply changes
  · rw [norm_mul,hm.unit,phase_norm,one_mul]
  · rw [norm_mul,hm.unit,phase_norm,one_mul]
  · have ha : θ ∅ n * θ {j,k} n = θ {j} n * θ {k} n := hm.affine ∅ j k n hn
    rw [mul_mul_mul_comm,ha,mul_mul_mul_comm (θ {j} n) (Gowers.e _)]
    simp only [hm.additive,phase_add]
    ring

#print axioms Mixed.face_periodic

end Cyclic.Sharp.Twist
end
