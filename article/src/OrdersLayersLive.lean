import OrdersLayersReduce
import OrdersLayersCut

/-! The forward invariant of the repeated operator. The centralizer
and the recorded scalar conditions are transported through both maps.
Only the second map has to be strict on every filtration layer. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
open Sharp (eps)
set_option autoImplicit false
variable {d e t k j n R S B : ℕ} {G : Model d} {H : Model e} {Q : Model t}

theorem Model.HasCentralizer.descend (h : G.HasCentralizer R) (π : G.Hom H)
    (hc : Continuous π.toFun) (hs : Function.Surjective (π.logQ hc))
    (hv : (G.layerQ 2).map (π.logQ hc) = H.layerQ 2) :
    H.HasCentralizer R := by
  obtain ⟨K,hk,hc'⟩ := h
  refine ⟨K.map (π.logQ hc),(codim_map_le_of_surjective hs K).trans hk,?_⟩
  intro x y hx hy
  obtain ⟨u,hu,rfl⟩ := (π.log_mem_map hc K x).mp hx
  rw [← H.log_mem_layerQ,← hv,π.log_mem_map] at hy
  obtain ⟨v,hv',rfl⟩ := hy
  rw [← π.mul,← π.mul,hc' u v hu ((G.log_mem_layerQ _ _).mp hv')]

theorem Model.HasCentralizer.mono (h : G.HasCentralizer R) (hr : R ≤ S) :
    G.HasCentralizer S := by
  obtain ⟨K,hk,hc⟩ := h
  exact ⟨K,hk.trans hr,hc⟩

namespace Layers
structure Live (k j n R : ℕ) (G : Model d) : Prop where
  dim : ∀ i, 2 ≤ i → i ≤ j → finrank ℚ (G.layerQ i) ≤ R*n^(k-i)
  centralizer : G.HasCentralizer (R*n^(k-1))
  recorded : G.Recorded (G.layerQ j) (R*n^(k-1))

theorem Live.two (hd : finrank ℚ (G.layerQ 2) ≤ R*n^(k-2))
    (hc : G.HasCentralizer (R*n^(k-1))) : Live k 2 n R G := by
  refine ⟨?_,hc,G.recorded_second _⟩
  intro i hi hi'
  rwa [show i = 2 by omega]

theorem Live.advance (h : Live k (j-1) n R G) (hj : 3 ≤ j) (hk : j ≤ k)
    (π : G.Hom H) (hc : Continuous π.toFun)
    (hker : (π.logQ hc).ker ≤ G.faceSpace j (B*n^(j-2)))
    (hface : (G.faceSpace j (B*n^(j-2))).map (π.logQ hc) = H.layerQ j)
    (hprev : ∀ i, i < j → (G.layerQ i).map (π.logQ hc) = H.layerQ i)
    (ρ : H.Hom Q) (hρ : Model.Strict ρ) (hr : (ρ.logQ hρ.cont).ker ≤ H.layerQ j)
    (hd : finrank ℚ (Q.layerQ j) ≤ S*n^(k-j)) :
    Live k j n (R+R*B+S) Q := by
  have hs : Function.Surjective (π.logQ hc) := by
    have he := hprev 1 (by omega)
    rw [Model.layerQ_one,Model.layerQ_one,Submodule.map_top] at he
    exact LinearMap.range_eq_top.mp he
  have hv := hprev 2 (by omega)
  have hle : R ≤ R+R*B+S := by omega
  constructor
  · intro i hi hi'
    rcases hi'.eq_or_lt with rfl | hlt
    · exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    rw [← hρ.map_layerQ,← hprev i hlt]
    exact (Submodule.finrank_map_le _ _).trans ((Submodule.finrank_map_le _ _).trans
      ((h.dim _ hi (by omega)).trans (Nat.mul_le_mul_right _ hle)))
  · exact ((h.centralizer.descend π hc hs hv).descend ρ hρ.cont hρ.logQ_surjective
      (hρ.map_layerQ _)).mono (Nat.mul_le_mul_right _ hle)
  have hrec := (h.recorded.promote (B*n^(j-2))).descend π hc hs hker hv
  rw [hface] at hrec
  have hd' := hrec.descend ρ hρ.cont hρ.logQ_surjective hr (hρ.map_layerQ 2)
  rw [hρ.map_layerQ] at hd'
  refine hd'.mono ?_
  have hw : R*n^(k-(j-1)) * (B*n^(j-2)) = R*B*n^(k-1) := by
    rw [mul_mul_mul_comm,← pow_add,show k-(j-1)+(j-2) = k-1 by omega]
  have hcost := Nat.mul_le_mul_right (B*n^(j-2)) (h.dim (j-1) (by omega) le_rfl)
  rw [hw] at hcost
  rw [add_mul,add_mul R (R*B)]
  exact (Nat.add_le_add_left hcost _).trans (Nat.le_add_right _ _)

def Finish (k j : ℕ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n →
    ∀ G : Model d, G.step = k → Live k j n R G → ∀ F : G.Readout, (∀ x, ‖F x‖ ≤ 1) →
      eps (R*n) ≤ ‖G.meanCube (k+1) F‖ → Compressed G F k n C

#print axioms Live.advance
end Layers
end Cyclic.Orders.Nil
end
