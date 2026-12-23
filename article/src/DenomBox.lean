import DenomScalarSimultaneous

/-! Section 8.3, bounded labels with an integral box of cube errors.
This proof uses one deterministic integer observation and a finite
character sample. It applies verbatim when vertices repeat, in small
groups, and in rank zero. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}

variable {H : Type} [AddCommGroup H] [Fintype H] {K : ℝ} {C : ℕ}

def budget (C n : ℕ) := 2 + (8*(n+rank C n)+n) + modelBits n n (rank C n) + n

def loss (C : ℕ) := (familyLoss C+1)*11

theorem boxed_result [Module ℚ V] (hex : IntegerExact C)
    (A : H → Prop) (q : H → V) (P : Fin d → V)
    (hn : 2 ≤ n) (hd : d ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hs : Cyclic.symbols A q ≤ 2^n) (he : size H^4/K ≤ num (boxed A q n P)) :
    Result A q K (loss C) (budget C n) ((budget C n)^33) := by
  obtain ⟨W,hw⟩ := joint_box hex A q P hn hk hkn hs he
  let S := fun x => A x ∧ RBox (modelBits n d (rank C n)) W (q x)
  let E := fun u => boxed A q n P u ∧ ∀ i, RBox (modelBits n d (rank C n)) W (q (vertex i u))
  have hi : ∀ u, E u → internal S u ∧ IBox n P (delta q u) :=
    fun _ hu => ⟨fun i => ⟨hu.1.1 i,hu.2 i⟩,hu.1.2⟩
  have hr : ∀ x, S x → RBox (modelBits n d (rank C n)) W (q x) := fun _ hx => hx.2
  have h₁ : 2 ≤ budget C n := by unfold budget; omega
  have h₂ : 8*(d+rank C n) + d ≤ budget C n := by unfold budget; omega
  have h₃ : modelBits n d (rank C n) ≤ budget C n := by
    simp only [budget,modelBits,scaleBits]
    omega
  have h₄ : n ≤ budget C n := by unfold budget; omega
  exact (combine hk hw hr hi h₁ h₂ h₃ h₄).restrict (fun _ h => ⟨h.1,rfl⟩)

theorem growth (C : ℕ) : Growth (budget C) := by
  have h := Growth.base
  have one := Growth.const 1
  have two := Growth.const 2
  have hr : Growth (rank C) := two.add ((h.mul (Growth.const 512)).pow C)
  have h₅ := hr.pow 5
  have hc : Growth (fun n => countBits n ((rank C n)^5) (rank C n+1)) :=
    ((hr.add one).add one).add ((h.add (h₅.add two)).mul (hr.add one))
  have hm : Growth (fun n => scaleBits n n ((rank C n)^5) (rank C n+1)) :=
    (((((Growth.const 4).add h).add h).add h₅).add (hr.add one)).add hc
  have hb : Growth (fun n => modelBits n n (rank C n)) :=
    (((Growth.const 16).mul hm).add h).add ((two.mul hm).add h₅)
  exact ((two.add (((Growth.const 8).mul (h.add hr)).add h)).add hb).add h

theorem uniform (C : ℕ) :
    ∃ c : ℕ, loss C ≤ c ∧ ∀ n : ℕ, 2 ≤ n →
      budget C n ≤ n^c ∧ (budget C n)^33 ≤ n^c := by
  obtain ⟨j,hj⟩ := growth C
  refine ⟨loss C+j+j*33,by omega,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  refine ⟨(hj n hn).trans (Nat.pow_le_pow_right hp (by omega)),?_⟩
  apply (Nat.pow_le_pow_left (hj n hn) 33).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp (by omega)

theorem box_result (rows : Rows) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n d : ℕ) (K : ℝ) (P : Fin d → V),
      2 ≤ n → d ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ num (boxed A q n P) → Result A q K C (n^C) (n^C) := by
  obtain ⟨j,hex⟩ := integer_exact rows
  obtain ⟨C,hC,hpow⟩ := uniform j
  refine ⟨C,?_⟩
  intro H V _ _ _ _ A q n d K P hn hd hk hkn hs he
  exact (boxed_result hex A q P hn hd hk hkn hs he).mono hk hC
    (hpow _ hn).1 (hpow _ hn).2

/-- The full box-error proposition with an absolute power cost in K,
uniform over all ranks, alphabets, inputs, and numerical label sizes. -/
theorem box_error (rows : Rows) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (n d : ℕ) (K : ℝ) (P : Fin d → V),
      2 ≤ n → d ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
      size H^4/K ≤ num (fun u : Box H => internal A u ∧
        ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^n) ∧ delta q u = ∑ j, z j • P j) →
      ∃ r ≤ n^C, ∃ (W : Fin r → V) (S : Finset H), size H/K^C ≤ len S ∧
        ∀ x ∈ S, A x ∧ ∃ z : Fin r → ℤ, (∀ j, (z j).natAbs ≤ 2^(n^C)) ∧
          q x = ∑ j, z j • W j :=
  box_result rows

#print axioms boxed_result
#print axioms uniform
#print axioms box_error

end Cyclic.Denom.Scalar
end
