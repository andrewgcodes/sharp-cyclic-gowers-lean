import OrdersMenuCell

/-! Both parts of the private word are measured before scaling.
Fixing the second tensor fixes the residue of the first. Its
integer choices and the two hidden residues then determine the
output independently of the dilation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour.Anchor (box card_box mem_box)
variable {I H V : Type} [AddCommGroup V] {d n : ℕ}

structure Sheet (I H V : Type) [AddCommGroup V] (d : ℕ) where
  D : ℕ
  cols : Fin d → I → ℝ
  Q : (I → ℝ) →+ (H → ℝ)
  read : ((I → ℝ) × (H → ℝ)) →+ V

namespace Sheet
variable (M : Sheet I H V d)

def admissible (n : ℕ) (v : V) : Prop :=
  ∃ (z : Fin d → ℤ) (x : I → ℝ) (a b : H → ℝ),
    (∀ i, (z i).natAbs ≤ 2^n) ∧ Bounded n x ∧ Bounded n a ∧ Bounded n b ∧
    Integral (x + M.D • ev M.cols z) ∧
    Integral (a - M.Q x) ∧ Integral (b - M.Q (ev M.cols z)) ∧
    v = M.read (x,a) + M.D • M.read (ev M.cols z,b)

abbrev Labels (I H : Type) (n d : ℕ) :=
  (↥(box d (2^n))) × (I → Digit n) × (H → Digit n) × (H → Digit n)

def output (l : Labels I H n d) :=
  let y := ev M.cols l.1.val
  let x := decode l.2.1 (-(M.D • y))
  let a := decode l.2.2.1 (M.Q x)
  let b := decode l.2.2.2 (M.Q y)
  M.read (x,a) + M.D • M.read (y,b)

lemma cover (v : V) (h : M.admissible n v) : ∃ l : Labels I H n d, M.output l = v := by
  obtain ⟨z,x,a,b,hz,hx,ha,hb,hc,he,hf,rfl⟩ := h
  obtain ⟨l₀,h₀⟩ := encode hx (show Integral (x - -(M.D • ev M.cols z)) by simpa using hc)
  obtain ⟨l₁,h₁⟩ := encode ha he
  obtain ⟨l₂,h₂⟩ := encode hb hf
  refine ⟨(⟨z,mem_box.mpr hz⟩,l₀,l₁,l₂),?_⟩
  simp only [output,h₀,h₁,h₂]

variable [Fintype I] [Fintype H]

def size (I H : Type) [Fintype I] [Fintype H] (d : ℕ) :=
  d + (Fintype.card I + (Fintype.card H + Fintype.card H))

lemma labels (n : ℕ) :
    Fintype.card (Labels I H n d) ≤ 2^((n+2)*size I H d) := by
  have h : 2*2^n+1 ≤ (2:ℕ)^(n+2) := by
    rw [pow_add];have : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow;omega
  have hf := digit_bound n
  unfold Digit at hf
  rw [Fintype.card_coe] at hf
  simp only [Labels,Fintype.card_prod,Fintype.card_coe,card_box,Fintype.card_fun]
  rw [size,mul_add,mul_add,mul_add,pow_add,pow_add,pow_add]
  simp only [pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.mul_le_mul (Nat.pow_le_pow_left hf _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hf _) (Nat.pow_le_pow_left hf _)))

theorem cost (n : ℕ) :
    ∃ T : Finset V, T.card ≤ 2^((n+2)*size I H d) ∧ ∀ v, M.admissible n v → v ∈ T := by
  refine ⟨(univ : Finset (Labels I H n d)).image M.output,
    card_image_le.trans ((card_univ).le.trans (labels n)),?_⟩
  intro v hv
  obtain ⟨l,hl⟩ := M.cover v hv
  exact mem_image.mpr ⟨l,mem_univ _,hl⟩

#print axioms cost
end Sheet
end Cyclic.Orders.Joint.Menu
end
