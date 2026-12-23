import DescentQ
import DescentZ

/-! Products and a sparse linear readout on the selected representatives. -/
noncomputable section
namespace Cyclic.Descent
open Coord Finset Partners.Strip Denom.Return
set_option autoImplicit false

variable {I A U : Type} [Fintype I] [Fintype A] [AddCommGroup U]
variable {m M d e p j : ℕ}

/-- Only central coordinates are read. -/
def readout (A : Type) [Fintype A] (α : I → ℝ) : Vec (Group.dim I A) →ₗ[ℝ] ℝ :=
  ∑ i, α i • LinearMap.proj (Group.Z A i)

lemma readout_join (α : I → ℝ) (b : I → Block A) :
    readout A α (Block.join b) = ∑ i, ((b i).z : ℚ) • α i := by
  simp only [readout,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    Block.join_z,Rat.smul_def,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem product (g : I → U → ℚ) (α : I → ℝ) (h : ∀ i, Block.Provides A m (g i))
    (hM : m ≤ M) (hd : Group.dim I A ≤ M) :
    Realization M (fun x => ∑ i, g i x • α i) := by
  choose b hb hc he using h
  refine ⟨_,hd,Group.model I A,Group.degree I A,Group.presentationHeight I A,
    _,Block.join_polynomial b hb,?_,readout A α,?_⟩
  · intro x
    exact (Block.join_bound _ (fun i => hc i x)).trans
      (pow_le_pow_right₀ (by norm_num) hM)
  · intro x
    rw [readout_join]
    simp only [he]

lemma rational_readout (L : (Fin e → ℚ) →ₗ[ℚ] ℝ) (v : Fin e → ℚ) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  have h : (∑ i, v i • (Pi.single i 1 : Fin e → ℚ)) = v := by
    simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using univ_sum_single v
  conv_lhs => rw [← h]
  rw [map_sum]
  simp only [map_smul]

lemma dim_le (j : ℕ) (hd : d ≤ m) (he : e ≤ m) :
    Group.dim (Fin d ⊕ Fin e) (Slot j) ≤ m * (4*j+6) := by
  simp only [Group.dim, Group.width, Slot, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin,Fintype.card_option]
  calc
    _ ≤ (m+m)*(j+1) + ((m+m)*(j+1) + (m+m)) := by gcongr
    _ = _ := by ring

lemma coord_quadratic {Q : J p j → Fin e → ℚ}
    (h : ∀ u i, ∃ a : ℤ, Cube.delta Q u i = (a:ℚ)) (i : Fin e) :
    QuadraticMod (fun x => Q x i) := by
  intro u
  exact h u i

variable [NeZero p]

/-- Geometric descent on the entire fixed section of the cover. -/
theorem realize {g : J p j → ℝ} (w : H p j) (h : Expansion m g) :
    Realization (m*(4*j+6)) (fun x => g (slice w x)) := by
  obtain ⟨d,hd,e,he,X,Y,α,s,Q,L,hX,hY,hQ,hδ,hg⟩ := h
  let b : Fin d ⊕ Fin e → H p j → ℚ :=
    Sum.elim (fun i y => Z (X i) (Y i) (slice w y + s i)) (fun i y => Q (slice w y) i)
  let c : Fin d ⊕ Fin e → ℝ := Sum.elim α (fun i => L (Pi.single i 1))
  have hb : ∀ i, Block.Provides (Slot j) m (b i) := by
    rintro (i|i)
    · exact ZBlock.provides (hX i) (hY i) w (s i)
    · exact QBlock.provides w (coord_quadratic hδ i) (fun x => hQ x i)
  have hm : m ≤ m*(4*j+6) := Nat.le_mul_of_pos_right _ (by omega)
  convert product b c hb hm (dim_le j hd he) using 1
  funext y
  rw [hg,rational_readout,Fintype.sum_sum_type]
  rfl

#print axioms product
#print axioms realize

end Cyclic.Descent
