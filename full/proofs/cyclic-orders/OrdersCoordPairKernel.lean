import OrdersCoordLayer
import OrdersNetworkPairLog

/-! Pull a paired ideal back along the diagonal and the first copy
of the second layer. Conjugation by diagonal points preserves both
copies. The mixed commutators therefore land in the side kernel. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Cyclic.Sharp.Vertical Module
open scoped Classical
set_option autoImplicit false
variable {d e R : ℕ} (G : Model d) (L : Submodule ℚ (VecQ (dim G)))

def K := L.comap (diagQ G)
def N := G.layerQ 2 ⊓ L.comap (sideQ G)

theorem log_mem_K (x : Vec d) :
    G.log x ∈ realSpace (K G L) ↔ (H G).log ((diag G).toFun x) ∈ realSpace L := by
  rw [K,realSpace_comap,Submodule.mem_comap,diag_log]

theorem log_mem_N (x : Vec d) :
    G.log x ∈ realSpace (N G L) ↔
      G.level 2 x ∧ (H G).log (pack G x 0) ∈ realSpace L := by
  rw [N,realSpace_inf,Submodule.mem_inf,G.log_mem_layerQ,realSpace_comap,Submodule.mem_comap]
  exact and_congr_right fun hx => by rw [side_log G hx]

theorem N_le : N G L ≤ G.layerQ 2 := inf_le_left

theorem codim_K :
    finrank ℚ (VecQ d ⧸ K G L) ≤ finrank ℚ (VecQ (dim G) ⧸ L) :=
  codim_comap_le (diagQ G) L

theorem dim_N :
    finrank ℚ (G.layerQ 2) ≤ finrank ℚ (N G L) + finrank ℚ (VecQ (dim G) ⧸ L) := by
  have h := codim_inf_le (G.layerQ 2) (L.comap (sideQ G))
  have hc := codim_comap_le (sideQ G) L
  have h₁ := (G.layerQ 2).finrank_quotient_add_finrank
  have h₂ := (N G L).finrank_quotient_add_finrank
  unfold N at *
  omega

lemma pack_side_mul {x y : Vec d} (hx : G.level 2 x) (hy : G.level 2 y) :
    pack G (G.mul x y) 0 = (H G).mul (pack G x 0) (pack G y 0) := by
  apply joint_injective G
  · rw [Model.Hom.mul,pack_left,pack_left,pack_left]
  rw [Model.Hom.mul,pack_right G (y := 0) (G.level_mul hx hy),
    pack_right G (y := 0) hx,pack_right G (y := 0) hy,G.zero_mul]

lemma pack_side_conj (t : Vec d) {x : Vec d} (hx : G.level 2 x) :
    pack G (G.mul (G.mul t x) (G.inv t)) 0 =
      (H G).mul ((H G).mul ((diag G).toFun t) (pack G x 0)) ((H G).inv ((diag G).toFun t)) := by
  have he : G.level 2 (G.mul (G.mul t x) (G.inv t)) :=
    (G.log_mem_layerQ 2 _).mp ((G.layerQ_ideal 2).conj_log t ((G.log_mem_layerQ 2 x).mpr hx))
  apply joint_injective G
  · simp only [Model.Hom.mul,Model.Hom.inv,diag_left,pack_left]
  rw [Model.Hom.mul,Model.Hom.mul,Model.Hom.inv,diag_right,
    pack_right G (y := 0) he,pack_right G (y := 0) hx,G.mul_zero,G.mul_inv]

lemma pack_side_comm (t : Vec d) {x : Vec d} (hx : G.level 2 x) :
    pack G (G.comm t x) 0 = (H G).comm ((diag G).toFun t) (pack G x 0) := by
  have he : G.level 2 (G.comm t x) :=
    G.level_mono (by decide : 2 ≤ 1+2) (G.level_comm (G.level_one t) hx)
  apply joint_injective G
  · simp only [Model.comm,Model.Hom.mul,Model.Hom.inv,diag_left,pack_left]
  rw [pack_right G (y := 0) he,Model.comm,Model.Hom.mul,Model.Hom.inv,
    Model.Hom.mul,Model.Hom.mul,diag_right,pack_right G (y := 0) hx,
    G.mul_zero,G.zero_mul,G.mul_inv]

variable (hL : (H G).ideal L)
include hL

theorem K_ideal : G.ideal (K G L) := by
  apply Model.ideal_of_log
  · intro x y hx hy
    rw [log_mem_K] at hx hy ⊢
    rw [Model.Hom.mul]
    exact hL.mul_log hx hy
  intro t x hx
  rw [log_mem_K] at hx ⊢
  rw [Model.Hom.mul,Model.Hom.mul,Model.Hom.inv]
  exact hL.conj_log _ hx

theorem N_ideal : G.ideal (N G L) := by
  apply Model.ideal_of_log
  · intro x y hx hy
    rw [log_mem_N] at hx hy ⊢
    rw [pack_side_mul G hx.1 hy.1]
    exact ⟨G.level_mul hx.1 hy.1,hL.mul_log hx.2 hy.2⟩
  intro t x hx
  rw [log_mem_N] at hx ⊢
  rw [pack_side_conj G t hx.1]
  exact ⟨(G.log_mem_layerQ 2 _).mp ((G.layerQ_ideal 2).conj_log t
    ((G.log_mem_layerQ 2 x).mpr hx.1)),hL.conj_log _ hx.2⟩

theorem comm_mem_N {t v : Vec d} (ht : G.log t ∈ realSpace (K G L)) (hv : G.level 2 v) :
    G.log (G.comm t v) ∈ realSpace (N G L) := by
  rw [log_mem_N,pack_side_comm G t hv]
  exact ⟨G.level_mono (by decide : 2 ≤ 1+2) (G.level_comm (G.level_one t) hv),
    hL.comm_log ((log_mem_K G L t).mp ht) _⟩

#print axioms log_mem_K
#print axioms log_mem_N
#print axioms K_ideal
#print axioms N_ideal
#print axioms codim_K
#print axioms dim_N
#print axioms comm_mem_N
end Cyclic.Orders.Nil.Pair
