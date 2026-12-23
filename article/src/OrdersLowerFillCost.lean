import OrdersLowerFillAnchor

/-! The powers below depend only on arity. In particular, each use
of the one-dimensional tree contributes polynomially in the input
bit length, including when the original cost radius is zero. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
set_option autoImplicit false

def phaseCost (b N j : ℕ) := count j * work b N j

def baseCost (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, N =>
    let w := phaseCost b (N+1+3*j) (j+1)
    3 * baseCost b j (N+1) * (2*w+1) + w

def totalCost (j b N : ℕ) :=
  2 * (baseCost b j (N+1) * initCost (j+1) + count (j+1)) + 1

def Poly (f : ℕ → ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ b N, f b N ≤ (b+N+2)^c

namespace Poly
variable {f g : ℕ → ℕ → ℕ}

lemma const (m : ℕ) : Poly (fun _ _ => m) := by
  exact ⟨m,fun _ _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma left : Poly (fun b _ => b) := ⟨1,by intros; simp only [pow_one]; omega⟩
lemma right : Poly (fun _ N => N) := ⟨1,by intros; simp only [pow_one]; omega⟩

lemma add (hf : Poly f) (hg : Poly g) : Poly (fun b n => f b n + g b n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨max a c + 1,fun b n => ?_⟩
  have h₁ := (ha b n).trans (Nat.pow_le_pow_right (by omega) (le_max_left a c))
  have h₂ := (hc b n).trans (Nat.pow_le_pow_right (by omega) (le_max_right a c))
  rw [pow_succ]
  exact (add_le_add h₁ h₂).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun b n => f b n * g b n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨c,hc⟩ := hg
  exact ⟨a+c,fun b n => by rw [pow_add]; exact Nat.mul_le_mul (ha _ _) (hc _ _)⟩

lemma pow (hf : Poly f) (s : ℕ) : Poly (fun b n => f b n ^ s) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*s,fun b n => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha _ _) s⟩

lemma comp (hf : Poly f) (hg : Poly g) : Poly (fun b n => f b (g b n)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨c,hc⟩ := (((left.add hg).add (const 2)).pow a)
  exact ⟨c,fun b n => (ha _ _).trans (hc b n)⟩

lemma price_poly : Poly price :=
  (left.mul (((const 30).mul ((right.add (const 1)).pow 2)).add (const 8))).add (const 1)

lemma work_poly (j : ℕ) : Poly (fun b n => work b n j) := by
  induction j with
  | zero => exact const 0
  | succ j ih => exact (price_poly.mul (const 2)).add (left.mul ih)

lemma base_poly (j : ℕ) : Poly (fun b n => baseCost b j n) := by
  induction j with
  | zero => exact const 1
  | succ j ih =>
    have hw : Poly (fun b n => phaseCost b (n+1+3*j) (j+1)) :=
      ((const (count (j+1))).mul (work_poly (j+1))).comp ((right.add (const 1)).add (const (3*j)))
    exact (((const 3).mul (ih.comp (right.add (const 1)))).mul
      (((const 2).mul hw).add (const 1))).add hw

lemma total_poly (j : ℕ) : Poly (totalCost j) :=
  ((const 2).mul ((((base_poly j).comp (right.add (const 1))).mul
    (const (initCost (j+1)))).add (const (count (j+1))))).add (const 1)

end Poly

theorem bound (j : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ b N, totalCost j b N ≤ (b+N+2)^C := by
  obtain ⟨C,hC⟩ := Poly.total_poly j
  exact ⟨C+1,by omega,fun b N => (hC b N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))⟩

#print axioms bound
end Cyclic.Orders.Agreement.Primitive
end
