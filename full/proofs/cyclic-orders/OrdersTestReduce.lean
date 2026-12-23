import OrdersTestUniform

/-! A full convolution growth bound controls each subsample
and all shorter binary sums by filling unused positions at zero. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable [Fintype I]

def visits (n : ℕ) (z : W → Z m) (A : I → Z m) :=
  univ.image (position (n:=n) z A)

theorem sample_le (n : ℕ) (z : W → Z m) (A : I → Z m) (f : X → I) :
    visits n z (A ∘ f) ⊆ visits n z A := by
  intro v hv
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  exact mem_image_of_mem _ (mem_univ (p.1,f ∘ p.2))

theorem binary_le (z : W → Z m) (A : I → Z m) (o : I) (ho : A o = 0)
    (a : Fin n → I) {d : ℕ} (h : n ≤ d) :
    univ.image (encoded z (A ∘ a)) ⊆ visits d z A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro v hv
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  let f := fun i => if p.2 i then a i else o
  refine mem_image.mpr ⟨(p.1,Fin.append f (fun _ : Fin k => o)),mem_univ _,?_⟩
  change z p.1 + ∑ i : Fin (n+k), A (Fin.append f (fun _ : Fin k => o) i) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,ho,sum_const_zero,add_zero,encoded]
  exact congrArg (z p.1 + ·) (sum_congr rfl fun i _ => by
    by_cases he : p.2 i = true <;> simp [f,bit,ho,he])

omit [Fintype I] [Fintype X] [Fintype W] in
theorem aligned_subsample (n : ℕ) (z : W → Z m) (A : I → Z m) (g : W → ℂ) (f : I → ℂ)
    (h : Aligned (position (n:=n) z A) (weight g f)) (s : X → I) :
    Aligned (position (n:=n) z (A ∘ s)) (weight g (f ∘ s)) :=
  fun x y he => h (x.1,s ∘ x.2) (y.1,s ∘ y.2) he

#print axioms binary_le
end Cyclic.Orders.Joint.Test
end
