import OrdersNetworkTorus
import OrdersDenomFrameDefs
import OrdersHaarDefs
import SharpDenomPrimitiveCut

/-! Every rational frequency space is the exact annihilator of
a primitive subtorus. Pulling the subtorus into a central frame
preserves its dimension and gives a rational central ideal. -/

noncomputable section
namespace Cyclic.Orders.Nil.Frame
open MeasureTheory Module UnitAddTorus Finset
open Cyclic.Sharp (Z Torus Primitive Ext haar steps rationalMass)
open Cyclic.Sharp.Vertical (extendQ)
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false
variable {d r t a R : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)} {δ : ℝ}

lemma orthogonal (W : Submodule ℚ (VecQ r)) :
    ∃ U : Submodule ℚ (VecQ r), finrank ℚ (VecQ r ⧸ U) ≤ finrank ℚ W ∧
      ∀ x ∈ W, ∀ y ∈ U, x ⬝ᵥ y = 0 := by
  let B := finBasis ℚ W
  let M : Matrix (Fin (finrank ℚ W)) (Fin r) ℚ := Matrix.of fun j => (B j).val
  refine ⟨M.mulVecLin.ker,?_,?_⟩
  · rw [M.mulVecLin.quotKerEquivRange.finrank_eq]
    exact M.mulVecLin.range.finrank_le.trans_eq (finrank_fin_fun _)
  intro x hx y hy
  have hv (j) : (B j).val ⬝ᵥ y = 0 := congrFun (LinearMap.mem_ker.mp hy) j
  have he := congrArg W.subtype (B.sum_repr ⟨x,hx⟩)
  rw [map_sum] at he
  change _ = x at he
  rw [← he,sum_dotProduct]
  refine sum_eq_zero fun j _ => ?_
  rw [map_smul,smul_dotProduct,Submodule.subtype_apply,hv,smul_zero]

lemma in_space (i : Primitive r t) {x : VecQ r} (h : ∀ y ∈ i.K, x ⬝ᵥ y = 0) :
    x ∈ Toral.space i := by
  rw [Toral.space,LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_transpose]
  funext j
  have hj := h _ (LinearMap.mem_range_self i.iq (Pi.single j 1))
  rw [Primitive.iq,Matrix.mulVecLin_apply,Matrix.dotProduct_mulVec,dotProduct_single,mul_one] at hj
  exact hj

theorem realize_space (W : Submodule ℚ (VecQ r)) :
    ∃ t : ℕ, ∃ i : Primitive r t, Toral.space i = W := by
  obtain ⟨U,hu,horth⟩ := orthogonal W
  obtain ⟨V,hv,hc⟩ := Primitive.cutting U
  let u := Sharp.Split.choose (Sharp.Split.freq V)
  let i := Primitive.ofSplit u
  refine ⟨_,i,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · exact fun x hx => in_space i (fun y hy => horth x hx y (hc V le_rfl u hy))
  have h := (Sharp.Split.freq V).rank_le_card_width.trans_eq (Fintype.card_fin _)
  rw [Toral.dim_space,Nat.sub_sub_self h,Sharp.Split.freq_rank]
  exact hv.trans hu

variable (A : Frame G N r) (i : Primitive r t)

def cut : Submodule ℚ (VecQ d) := i.K.map A.φ

lemma cut_le : A.cut i ≤ N := by
  refine le_trans ?_ A.range_eq.le
  rintro _ ⟨y,_,rfl⟩
  exact LinearMap.mem_range_self _ _

theorem cut_ideal : G.ideal (A.cut i) :=
  (A.central.mono (A.cut_le i)).ideal

theorem cut_dim : finrank ℚ (A.cut i) = t := by
  have hi : Function.Injective (A.φ.comp i.K.subtype) :=
    A.inj.comp i.K.subtype_injective
  have he := (LinearMap.finrank_range_of_inj hi).trans i.dimension
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  exact he

theorem cut_codim :
    finrank ℚ (VecQ d ⧸ A.cut i) = finrank ℚ (VecQ d ⧸ N) + (r-t) := by
  have h := (A.cut i).finrank_quotient_add_finrank
  rw [A.cut_dim] at h
  have hn := N.finrank_quotient_add_finrank
  have hr := A.dim_eq
  have ht := i.le_dim
  omega

theorem cut_real : realSpace (A.cut i) = (realSpace i.K).map (extendQ A.φ) :=
  realSpace_map _ _

#print axioms realize_space
#print axioms cut_ideal
#print axioms cut_codim
end Cyclic.Orders.Nil.Frame
end
