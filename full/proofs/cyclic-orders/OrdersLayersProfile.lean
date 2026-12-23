import OrdersLayersDefs
import OrdersCoordPairQuot
import OrdersPromoteDefs

/-! The profile under a filtered pullback and under intersection.
The side map takes the original i-th layer into paired layer i-1,
while the diagonal preserves the index. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module Sharp.Vertical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {H : Model e}
  {U W : Submodule ℚ (VecQ d)} {L : Submodule ℚ (VecQ e)} {D E : ℕ → ℕ}

lemma layer_dim_eq (U W : Submodule ℚ (VecQ d)) :
    finrank ℚ (U.map W.mkQ) + finrank ℚ ↥(W ⊓ U) = finrank ℚ U := by
  have h := (W.mkQ.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_eq,Submodule.range_subtype,
    inf_comm U W] at h
  exact h

lemma layer_pull_le (f : VecQ d →ₗ[ℚ] VecQ e) (U : Submodule ℚ (VecQ d))
    (L : Submodule ℚ (VecQ e)) :
    finrank ℚ (U.map (L.comap f).mkQ) ≤ finrank ℚ ((U.map f).map L.mkQ) := by
  have he := layer_dim_eq U (L.comap f)
  have hh := ((L.mkQ.comp f).comp U.subtype).finrank_range_add_finrank_ker
  change finrank ℚ (L.mkQ.comp (f.comp U.subtype)).range +
    finrank ℚ ((L.mkQ.comp f).comp U.subtype).ker = _ at hh
  rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype,
    LinearMap.ker_comp,LinearMap.ker_comp,Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_eq,Submodule.range_subtype,
    inf_comm U (L.comap f)] at hh
  omega

theorem Model.Profile.pull (h : H.Profile L D) (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ i, (G.layerQ i).map f ≤ H.layerQ i) : G.Profile (L.comap f) D :=
  fun i hi => (layer_pull_le _ _ _).trans
    ((Submodule.finrank_mono (Submodule.map_mono (hf i))).trans (h i hi))

theorem Model.Profile.inf (hu : G.Profile U D) (hw : G.Profile W E) :
    G.Profile (U ⊓ W) (fun i => D i + E i) := by
  intro i hi
  have h1 := layer_dim_eq (G.layerQ i) U
  have h2 := layer_dim_eq (G.layerQ i) W
  have h3 := layer_dim_eq (G.layerQ i) (U ⊓ W)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ G.layerQ i) (W ⊓ G.layerQ i)
  have h5 := Submodule.finrank_mono (sup_le (inf_le_right (a := U)) (inf_le_right (a := W))
    : (U ⊓ G.layerQ i) ⊔ (W ⊓ G.layerQ i) ≤ G.layerQ i)
  rw [show (U ⊓ G.layerQ i) ⊓ (W ⊓ G.layerQ i) = U ⊓ W ⊓ G.layerQ i by
    simp only [inf_left_comm, inf_comm, inf_idem]] at h4
  change _ ≤ D i + E i
  have := hu i hi
  have := hw i hi
  omega

theorem Model.Profile.mono (hu : G.Profile U D) (h : ∀ i, 1 ≤ i → D i ≤ E i) :
    G.Profile U E := fun i hi => (hu i hi).trans (h i hi)

namespace Pair
variable (G : Model d) {J : Submodule ℚ (VecQ (dim G))}

theorem diagQ_eq : diagQ G = (diag G).logQ (diag_continuous G) := by
  apply LinearMap.ext
  intro x
  have he := (diag G).logQ_map (diag_continuous G) (G.exp (realQ x))
  rw [diag_log,G.log_exp,extendQ_apply,extendQ_apply] at he
  exact BCH.rat_injective he.symm

theorem profile_K (h : (Pair.H G).Profile J D) : G.Profile (K G J) D := by
  rw [K,diagQ_eq]
  exact h.pull _ ((diag G).layers_le _)

lemma side_layer (i : ℕ) (hi : 1 ≤ i) :
    (G.layerQ (i+1)).map (sideQ G) ≤ (Pair.H G).layerQ i := by
  rintro _ ⟨x,hx,rfl⟩
  have h : G.level (i+1) (realQ x) :=
    (G.mem_layerQ _ _).mp (realSpace_mem hx)
  rw [← realQ_mem_realSpace_iff,← extendQ_apply,Model.mem_layerQ,← Model.exp_level,
    side_exp G (G.level_mono (show 2 ≤ i+1 by omega) h),level_iff,pack_left,
    pack_right G (y := 0) ((G.exp_level _ _).mpr (G.level_mono (by omega) h))]
  exact ⟨G.level_mono (show i ≤ i+1 by omega) ((G.exp_level _ _).mpr h),(G.exp_level _ _).mpr h⟩

theorem profile_N (h : (Pair.H G).Profile J D) (i : ℕ) (hi : 1 ≤ i) :
    finrank ℚ ((G.layerQ (i+1)).map (N G J).mkQ) ≤ D i := by
  have hd := (layer_pull_le (sideQ G) (G.layerQ (i+1)) J).trans
    ((Submodule.finrank_mono (Submodule.map_mono (side_layer G i hi))).trans (h i hi))
  have ha := layer_dim_eq (G.layerQ (i+1)) (N G J)
  have hb := layer_dim_eq (G.layerQ (i+1)) (J.comap (sideQ G))
  have hn : N G J ⊓ G.layerQ (i+1) = J.comap (sideQ G) ⊓ G.layerQ (i+1) := by
    rw [N,inf_right_comm,inf_eq_right.mpr (G.layerQ_antitone (show 2 ≤ i+1 by omega)),inf_comm]
  rw [hn] at ha
  omega

#print axioms profile_K
#print axioms profile_N
#print axioms Model.Profile.inf
end Pair
end Cyclic.Orders.Nil
end
