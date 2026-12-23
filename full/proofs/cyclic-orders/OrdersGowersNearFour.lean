import OrdersGowersNearFourSections

/-! Actual spectrum refinement. The normalized representatives are
those of the input frequencies on the entire retained set. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Gowers Gowers.Glue
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Spectrum
open U3.Analytic
variable {p n : ℕ} [NeZero p]

def vecOne (p : ℕ) : ZMod p ≃ X p 1 where
  toFun x := ![x]
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i; rfl

def vecTwo (p : ℕ) : ZMod p × ZMod p ≃ X p 2 where
  toFun z := ![z.1,z.2]
  invFun v := (v 0,v 1)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

omit [NeZero p] in
lemma face_cons {d : ℕ} (f : ZMod p → ℝ) (a : ZMod p) (v : X p d) :
    faceFn f (Fin.cons a v) = row (faceFn f v) a := by
  funext x
  rw [faceFn,prod_vertices_succ]
  simp only [vertex_cons,vertex_cons_insert]
  rfl

omit [NeZero p] in
lemma face_one (f : ZMod p → ℝ) (a : ZMod p) :
    faceFn f ![a] = row f a := by
  have h : ![a] = Fin.cons a (0 : X p 0) := by funext i; fin_cases i; rfl
  rw [h,face_cons]
  have hzero : faceFn f (0 : X p 0) = f := by
    funext x
    rw [faceFn,Fintype.prod_unique]
    simp [vertex]
  rw [hzero]

omit [NeZero p] in
lemma face_two (f : ZMod p → ℝ) (a x : ZMod p) :
    faceFn f ![a,x] = row (row f x) a := by
  have h : ![a,x] = Fin.cons a ![x] := by funext i; fin_cases i <;> rfl
  rw [h,face_cons,face_one]

omit [NeZero p] in
lemma face_two' (f : ZMod p → ℝ) (a x : ZMod p) :
    faceFn f ![a,x] = row (row f a) x := by
  rw [face_two]
  funext u
  simp only [row,add_assoc,add_comm a x]
  ring

theorem one (hn : 1 ≤ n) {f : ZMod p → ℝ} (hf : unit f)
    (E : X p 1 → Prop) (ξ : X p 1 → ZMod p) (he : eps n ≤ Cube.pr E)
    (hm : ∀ x, E x → eps n ≤ freqMass f x (ξ x)) :
    ∃ S : ZMod p → Prop, (∀ a, S a → E ![a]) ∧ eps (600*n) ≤ Cube.pr S ∧
      Freiman S (fun a => ((ξ ![a]).val:ℝ)/p) := by
  apply line hn hf (fun a => E ![a]) (fun a => ξ ![a]) (he.trans_eq (Ordered.pr_bij (vecOne p) E).symm)
  intro a ha
  simpa only [freqMass,face_one,mass] using hm ![a] ha

theorem two (hn : 1 ≤ n) {f : ZMod p → ℝ} (hf : unit f)
    (E : X p 2 → Prop) (ξ : X p 2 → ZMod p) (he : eps n ≤ Cube.pr E)
    (hm : ∀ x, E x → eps n ≤ freqMass f x (ξ x)) :
    ∃ S : ZMod p × ZMod p → Prop, (∀ z, S z → E ![z.1,z.2]) ∧
      eps (1202*(1202*n)) ≤ Cube.pr S ∧ Separate S (fun a x => ((ξ ![a,x]).val:ℝ)/p) := by
  refine both hn hf (fun z => E ![z.1,z.2]) (fun a x => ξ ![a,x])
    (he.trans_eq (Ordered.pr_bij (vecTwo p) E).symm) ?_ ?_
  · intro a x h
    simpa only [freqMass,face_two',mass] using hm ![a,x] h
  intro a x h
  simpa only [freqMass,face_two,mass] using hm ![a,x] h

end Spectrum

theorem spectrum_one (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [Fact (Nat.Prime p)], 2 ≤ n →
    ∀ {f : ZMod p → ℝ}, unit f → ∀ (E : X p 1 → Prop) (ξ : X p 1 → ZMod p),
      eps (A*n) ≤ Cube.pr E → (∀ x, E x → eps (A*n) ≤ freqMass f x (ξ x)) →
      ∃ S : ZMod p → Prop, (∀ a, S a → E ![a]) ∧ eps (C*n) ≤ Cube.pr S ∧
        Freiman S (fun a => ((ξ ![a]).val:ℝ)/p) := by
  refine ⟨600*A,by omega,?_⟩
  intro n p _ hn f hf E ξ he hm
  rw [Nat.mul_assoc]
  exact Spectrum.one (Nat.mul_pos hA (by omega)) hf E ξ he hm

theorem spectrum_two (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [Fact (Nat.Prime p)], 2 ≤ n →
    ∀ {f : ZMod p → ℝ}, unit f → ∀ (E : X p 2 → Prop) (ξ : X p 2 → ZMod p),
      eps (A*n) ≤ Cube.pr E → (∀ x, E x → eps (A*n) ≤ freqMass f x (ξ x)) →
      ∃ S : ZMod p × ZMod p → Prop, (∀ z, S z → E ![z.1,z.2]) ∧
        eps (C*n) ≤ Cube.pr S ∧ Separate S (fun a x => ((ξ ![a,x]).val:ℝ)/p) := by
  refine ⟨1202*(1202*A),by omega,?_⟩
  intro n p _ hn f hf E ξ he hm
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Spectrum.two (Nat.mul_pos hA (by omega)) hf E ξ he hm

#print axioms spectrum_one
#print axioms spectrum_two
end Cyclic.Orders.NearFour
end
