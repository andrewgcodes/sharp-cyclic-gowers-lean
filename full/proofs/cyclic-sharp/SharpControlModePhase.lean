import SharpControlMode
import SharpDenomGaugeShift

/-!
# The retained phases on the quotient

All integral labels in the affine rational coset are allowed. The
criterion below is independent of which basis was used in the chart.
Right multiplication by a kernel element preserves the corresponding
straightened phase as a real number before exponentiation.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (χ : Z (count G 3))
  {l₀ l : MidFreq G} {W : Submodule ℚ (LabelQ G)}
  {T : Submodule ℝ (Horiz G)} {k : Vec d}

def characterValue (l : MidFreq G) (g : Vec d) :=
  pairing l (middle G g) + pairing χ (part G 3 g) - q G χ (part G 1 g)

lemma pair_coset (hk : K G χ l₀ W T k) (hl : coset G W l₀ l) :
    pairing l (middle G k) = pairing l₀ (middle G k) := by
  have h := hk.2.1 _ hl
  simp only [realQ,rat,dotProduct,Pi.sub_apply,Int.cast_sub,Rat.cast_sub,Rat.cast_intCast,
    sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at h
  exact h

lemma characters (hk : K G χ l₀ W T k) (hl : coset G W l₀ l) :
    characterValue G χ l k = 0 := by
  rw [characterValue,pair_coset G χ hk hl]
  exact hk.2.2

lemma clear_label (b : LabelQ G) :
    ∃ (m : ℕ) (l : MidFreq G), 0 < m ∧ rat l = (m : ℚ) • b := by
  have h : Transfer.RatVec (realQ b) := fun i => ⟨b i,rfl⟩
  obtain ⟨m,hm,he⟩ := h.clear
  unfold Coord.Resolution.IsZ at he
  choose l hl using he
  refine ⟨m,l,hm,?_⟩
  funext i
  apply Rat.cast_injective (α := ℝ)
  rw [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
  exact (Rat.cast_intCast _).trans (hl i).symm

theorem kernel_iff_all :
    K G χ l₀ W T k ↔ part G 1 k ∈ T ∧
      ∀ l, coset G W l₀ l → characterValue G χ l k = 0 := by
  refine ⟨fun hk => ⟨hk.1,fun _ hl => characters G χ hk hl⟩,?_⟩
  rintro ⟨ht,h⟩
  have h0 := h l₀ (by rw [coset,sub_self,show rat (0:MidFreq G) = 0 by ext;simp [rat]];exact W.zero_mem)
  refine ⟨ht,fun b hb => ?_,h0⟩
  obtain ⟨m,j,hm,hj⟩ := clear_label G b
  have hl : coset G W l₀ (l₀+j) := by
    rw [coset,add_sub_cancel_left,hj]
    exact W.smul_mem _ hb
  have he := h (l₀+j) hl
  rw [characterValue,pairing_add] at he
  rw [characterValue] at h0
  have hz : pairing j (middle G k) = 0 := by linarith only [h0,he]
  change realZ j ⬝ᵥ middle G k = 0 at hz
  rw [← realQ_rat,hj,realQ_smul,Rat.cast_natCast,smul_dotProduct,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

variable (U : Split (M G χ))

def phase (l : MidFreq G) (g : Vec d) :=
  pairing l (part G 2 g) + pairing χ (part G 3 g) - Γ G χ U (part G 1 g,l)

lemma phase_step (g : Vec d) (hk : part G 1 k ∈ kernel G χ) (l : MidFreq G) :
    phase G χ U l (G.mul g k) - phase G χ U l g =
      characterValue G χ l k +
        (pairing l (B G (passPart G χ U (part G 1 g)) (part G 1 k)) +
          A G χ (passPart G χ U (part G 1 g)) (part G 1 k)) / 2 := by
  have he := passive_increment G χ U (part G 1 g) l hk
  simp only [increment,passivePhase,H] at he
  simp only [phase,first_mul,second_mul,third_mul,characterValue,middle,map_sub,map_add,
    map_smul,smul_eq_mul,(mem_kernel G χ _).mp hk]
  linarith only [he]

theorem phase_invariant (hR : Radical G χ W T)
    (ho : ∀ z ∈ T, ∀ x, obstruction G χ l₀ x z = 0)
    (hk : K G χ l₀ W T k) (hl : coset G W l₀ l) (g : Vec d) :
    phase G χ U l (G.mul g k) = phase G χ U l g := by
  let u := passPart G χ U (part G 1 g)
  have h := ho _ hk.1 u
  rw [obstruction_apply,evenA_eq G χ (pass_mem G χ U _) (hR.passive hk.1)] at h
  apply sub_eq_zero.mp
  rw [phase_step G χ U g (hR.passive hk.1),characters G χ hk hl,
    Radical.label_eq G χ hR hk.1 hl,h,zero_div,add_zero]

#print axioms kernel_iff_all
#print axioms phase_step
#print axioms phase_invariant
end Cyclic.Sharp.Vertical.SparseChart
