import OrdersHaarCut

/-! A single power can absorb all the losses in the dimension.
The dyadic scales of the cube integrals stay linear throughout. -/
noncomputable section
namespace Cyclic.Orders.Nil.Cost
set_option autoImplicit false
def Poly (f : ℕ → ℕ) : Prop := ∃ a b : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ a*n^b

theorem Poly.term (a b : ℕ) : Poly (fun n => a*(b*n)^a) := by
  refine ⟨a*b^a,a,fun n _ => ?_⟩
  simp only [mul_pow,mul_assoc,le_refl]

variable {f g : ℕ → ℕ}

lemma Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,j⟩ := hg
  refine ⟨a+c,b+d,fun n hn => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (Nat.le_add_right _ _)))) ((j n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (Nat.le_add_left _ _))))

lemma Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,j⟩ := hg
  refine ⟨a*c,b+d,fun n hn => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h n hn) (j n hn)

lemma Poly.center {l : ℕ → ℕ} (hf : Poly f) (hg : Poly g) (hl : Poly l) :
    Poly (fun n => centerCost (f n) (g n) (l n)) := by
  have h := hf.add (hf.mul hg)
  have j := (h.add (h.mul hf)).add hf
  exact (j.add hl).add (j.mul hf)

lemma Poly.bound (hf : Poly f) (q : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ q ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → f n ≤ C*n^C := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a+b+q+1,by omega,by omega,?_⟩
  intro n hn
  exact (h n (by omega)).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem absorb (a b c p q r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ c*r ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
      centerCost (a*(p*n)^a) (a*(q*n)^a) (b*(r*n)^b) + c*(r*n)^c + a*(p*n)^a ≤ C*n^C :=
  ((((Poly.term a p).center (Poly.term a q) (Poly.term b r)).add
      (Poly.term c r)).add (Poly.term a p)).bound (c*r)

#print axioms absorb
end Cyclic.Orders.Nil.Cost
end
