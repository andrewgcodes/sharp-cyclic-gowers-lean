import OrdersCoordAdjointQ

/-! Cut a rational subspace to commute modulo an ideal. One argument
at a time, the condition is the vanishing of an adjoint displacement
in a linear quotient. The final cut removes the vertical intersection. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} (G : Model d)

variable {A R : ℕ} {U T W N : Submodule ℚ (VecQ d)}

private lemma cost_finset {ι : Type} (B : ι → Submodule ℚ (VecQ d)) (s : Finset ι)
    (h : ∀ i, finrank ℚ (VecQ d ⧸ B i) ≤ R) :
    finrank ℚ (VecQ d ⧸ s.inf B) ≤ s.card * R := by
  induction s using Finset.induction_on with
  | empty =>
    rw [inf_empty,card_empty,Nat.zero_mul]
    have he := (⊤ : Submodule ℚ (VecQ d)).finrank_quotient_add_finrank
    rw [finrank_top] at he
    omega
  | @insert i s hi ih =>
    rw [inf_insert,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (codim_inf_le _ _).trans (Nat.add_le_add (h i) ih)

private lemma basis_annihilates (P : Submodule ℚ (VecQ d))
    (L : Vec d →ₗ[ℝ] Vec d)
    (h : ∀ i, L (realQ ((finBasis ℚ P i).val)) = 0) : realSpace P ≤ L.ker := by
  apply realSpace_le
  intro y hy
  have he : realQ y = ∑ i, ((finBasis ℚ P).repr ⟨y,hy⟩ i : ℝ) • realQ (finBasis ℚ P i).val := by
    have hs := congrArg P.subtype ((finBasis ℚ P).sum_repr ⟨y,hy⟩)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at hs
    funext j
    have hr := congrArg (fun z : VecQ d => (z j:ℝ)) hs
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Cyclic.Sharp.Vertical.realQ,
      Rat.cast_sum,Rat.cast_mul] using hr.symm
  rw [LinearMap.mem_ker,he,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul,h,smul_zero]

theorem centralizing_cut (P : Submodule ℚ (VecQ d)) :
    ∃ B : Submodule ℚ (VecQ d),
      finrank ℚ (VecQ d ⧸ B) ≤ finrank ℚ P * finrank ℚ (G.layerQ 2) ∧
      ∀ x, G.log x ∈ realSpace B → realSpace P ≤ (G.adjDiff x).ker := by
  let v := fun i => (finBasis ℚ P i).val
  let D := fun i => (G.adjDiffQ (v i)).ker
  refine ⟨univ.inf D,?_,?_⟩
  · have he := cost_finset D univ (fun i => G.adjDiffQ_cost (v i))
    simpa only [card_univ,Fintype.card_fin] using he
  intro x hx
  apply basis_annihilates
  intro i
  have hi : univ.inf D ≤ D i := Finset.inf_le (mem_univ i)
  exact G.adjDiffQ_centralizes (v i) (realSpace_mono hi hx)

theorem cut_comm {U' : Submodule ℚ (VecQ d)} (hW : G.ideal W) (h : G.CommInto U' U W) :
    ∃ J ≤ U', finrank ℚ (VecQ d ⧸ J) ≤
      finrank ℚ (VecQ d ⧸ U') + finrank ℚ (VecQ d ⧸ U) * finrank ℚ (G.layerQ 2) ∧
      ∀ x y, G.log x ∈ realSpace J → G.log (G.comm x y) ∈ realSpace W := by
  obtain ⟨P,hP⟩ := U.exists_isCompl
  obtain ⟨B,hB,hc⟩ := G.centralizing_cut P
  refine ⟨U' ⊓ B,inf_le_left,?_,?_⟩
  · rw [(U.quotientEquivOfIsCompl P hP).finrank_eq]
    exact (codim_inf_le _ _).trans (Nat.add_le_add_left hB _)
  intro x y hx
  rw [realSpace_inf,Submodule.mem_inf] at hx
  rw [← G.adjDiff_comm hW]
  have hy : G.log y ∈ realSpace U ⊔ realSpace P := by
    rw [← realSpace_sup,hP.sup_eq_top,realSpace_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,p,hp,he⟩ := Submodule.mem_sup.mp hy
  have hu' := h x (G.exp u) hx.1 (by rwa [G.log_exp])
  rw [← G.adjDiff_comm hW,G.log_exp] at hu'
  rw [← he,map_add,LinearMap.mem_ker.mp (hc x hx.2 hp),add_zero]
  exact hu'

theorem cut_horizontal (hT : finrank ℚ (VecQ d ⧸ T) ≤ A)
    (hV : finrank ℚ (G.layerQ 2) ≤ R) (hN : G.Central N) (hTT : G.CommInto T T N) :
    ∃ U ≤ T, finrank ℚ (VecQ d ⧸ U) ≤ A + A*R + R ∧ U ⊓ G.layerQ 2 = ⊥ ∧
      ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N := by
  obtain ⟨J,hJ,hc,hm⟩ := G.cut_comm hN.ideal hTT
  obtain ⟨B,hB⟩ := (G.layerQ 2).exists_isCompl
  refine ⟨J ⊓ B,inf_le_left.trans hJ,?_,?_,fun x y hx => hm x y (realSpace_mono inf_le_left hx)⟩
  · refine (codim_inf_le _ _).trans (Nat.add_le_add
      (hc.trans (Nat.add_le_add hT (Nat.mul_le_mul hT hV))) ?_)
    rwa [(B.quotientEquivOfIsCompl _ hB.symm).finrank_eq]
  rw [inf_assoc,hB.symm.inf_eq_bot,inf_bot_eq]

#print axioms centralizing_cut
#print axioms cut_comm
#print axioms cut_horizontal
end Cyclic.Orders.Nil.Model
