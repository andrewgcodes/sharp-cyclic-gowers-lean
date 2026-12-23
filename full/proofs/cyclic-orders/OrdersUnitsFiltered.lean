import OrdersUnitsLift
import OrdersBracket

/-! If the undilated rational presentation is filtered onto, the
integrated map has exactly the same image on each filtered layer.
This applies to the actual unitriangular blocks from the tensor theorem. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp.Vertical
open scoped ContDiff
set_option autoImplicit false
variable {d e : ℕ} {U : Model e} {G : Model d}

namespace Units

theorem Presentation.dilate_layer (P : Presentation U G) (n : ℕ) {m : ℚ} (hm : m ≠ 0) :
    (P.S ⊓ U.layerQ n).map (dilation U m) = P.S ⊓ U.layerQ n := by
  have h (c : ℚ) (x : VecQ e) (hx : x ∈ P.S ⊓ U.layerQ n) :
      dilation U c x ∈ P.S ⊓ U.layerQ n := by
    refine ⟨P.grade c _ hx.1,?_⟩
    intro i hi
    change c^U.w i * x i = 0
    rw [hx.2 i hi,mul_zero]
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (h m)) ?_
  intro x hx
  refine ⟨_,h m⁻¹ x hx,?_⟩
  funext j
  change m^U.w j * ((m⁻¹)^U.w j * x j) = x j
  rw [inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ hm)]

theorem Cover.group_layer (Q : Cover U G) (n : ℕ)
    (h : (Q.S ⊓ U.layerQ n).map Q.q = G.layerQ n) :
    Q.map '' {x | Q.Inside x ∧ U.level n x} = {y | G.level n y} := by
  have he := congrArg realSpace h
  rw [realSpace_map,realSpace_inf] at he
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,⟨hx,hl⟩,rfl⟩
    change G.level n (G.exp _)
    rw [G.exp_level,← G.mem_layerQ,← he]
    exact ⟨U.log x,⟨hx,(U.log_mem_layerQ _ _).mpr hl⟩,rfl⟩
  intro y hy
  exact ⟨_,⟨Q.section_mem y,Q.section_level hy⟩,Q.section_map y⟩

theorem Cover.smooth_map (Q : Cover U G) : ContDiff ℝ ∞ Q.map :=
  G.smooth_exp.comp ((extendQ Q.q).toContinuousLinearMap.contDiff.comp U.smooth_log)

theorem Presentation.filtered_cover (P : Presentation U G)
    (hp : ∀ n, (P.S ⊓ U.layerQ n).map P.q = G.layerQ n) :
    ∃ (M : ℕ) (Q : Cover U G), 0 < M ∧ Q.S = P.S ∧ Q.q = P.q.comp (dilation U M) ∧
      (∀ n, (Q.S ⊓ U.layerQ n).map Q.q = G.layerQ n) ∧
      ∀ n, Q.map '' {x | Q.Inside x ∧ U.level n x} = {y | G.level n y} := by
  obtain ⟨M,Q,hm,hs,hq⟩ := P.scaled_cover
  have h (n : ℕ) : (Q.S ⊓ U.layerQ n).map Q.q = G.layerQ n := by
    rw [hs,hq,Submodule.map_comp,P.dilate_layer n (by positivity),hp]
  exact ⟨M,Q,hm,hs,hq,h,fun n => Q.group_layer n (h n)⟩

end Units

namespace Model
open Blocks
theorem JointCost.lattice_blocks {B : ℕ} (h : G.JointCost ⊥ B) (hk : 1 ≤ G.step) :
    ∃ (n : ℕ) (f : Fin n → Shape G.step), 1 ≤ n ∧ n ≤ 2^G.step * B + 1 ∧
      ∃ Q : Units.Cover (ambient f) G,
        (∀ i, (Q.S ⊓ (ambient f).layerQ i).map Q.q = G.layerQ i) ∧
        ∀ i, Q.map '' {x | Q.Inside x ∧ (ambient f).level i x} = {y | G.level i y} := by
  obtain ⟨n,f,hn,hb,P,hp⟩ := h.filtered_blocks hk
  obtain ⟨_,Q,_,_,_,hr,hg⟩ := P.filtered_cover hp
  exact ⟨n,f,hn,hb,Q,hr,hg⟩

#print axioms JointCost.lattice_blocks
end Model
end Cyclic.Orders.Nil
end
