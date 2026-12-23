import OrdersArrayLiftRebuild

/-! Retain at least i units of the original weight k
after paying for the sample degree. The zero polynomial
belongs to every layer, including those above k. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {l : ℕ} {f g : Sample m → ℝ}


def Depth (i k : ℕ) (f : Sample m → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℝ,
    (P = 0 ∨ P.totalDegree + i ≤ k) ∧ ∀ y, eval y P = f y

lemma Depth.zero (i k : ℕ) : Depth (m:=m) i k (fun _ => 0) :=
  ⟨0,Or.inl rfl,fun y => map_zero (eval y)⟩

lemma Depth.weaken (h : Depth i k f) (hi : j ≤ i) (hk : k ≤ l) : Depth j l f := by
  obtain ⟨P,hp,he⟩ := h
  exact ⟨P,hp.imp_right (fun _ => by omega),he⟩

lemma Depth.add (hf : Depth i k f) (hg : Depth i k g) : Depth i k (fun y => f y + g y) := by
  obtain ⟨P,hp,hP⟩ := hf
  obtain ⟨Q,hq,hQ⟩ := hg
  refine ⟨P+Q,?_,fun y => by rw [map_add,hP,hQ]⟩
  rcases hp with rfl|hp
  · rwa [zero_add]
  rcases hq with rfl|hq
  · rw [add_zero]
    exact Or.inr hp
  exact Or.inr (by have := totalDegree_add P Q; omega)

lemma Depth.mul (hf : Depth i k f) (hg : Depth j l g) :
    Depth (i+j) (k+l) (fun y => f y * g y) := by
  obtain ⟨P,hp,hP⟩ := hf
  obtain ⟨Q,hq,hQ⟩ := hg
  refine ⟨P*Q,?_,fun y => by rw [map_mul,hP,hQ]⟩
  rcases hp with rfl|hp
  · exact Or.inl (zero_mul _)
  rcases hq with rfl|hq
  · exact Or.inl (mul_zero _)
  exact Or.inr (by have := totalDegree_mul P Q; omega)

lemma Depth.scale (c : ℝ) (hf : Depth i k f) : Depth i k (fun y => c * f y) := by
  have hc : Depth (m:=m) 0 0 (fun _ => c) :=
    ⟨C c,Or.inr (by simp),fun y => by rw [eval_C]⟩
  simpa only [zero_add] using hc.mul hf

lemma Depth.sub (hf : Depth i k f) (hg : Depth i k g) :
    Depth i k (fun y => f y - g y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

#print axioms Depth.zero
#print axioms Depth.weaken
#print axioms Depth.add
#print axioms Depth.mul
#print axioms Depth.scale
#print axioms Depth.sub

end Cyclic.Orders.Joint.ArrayLift
end
