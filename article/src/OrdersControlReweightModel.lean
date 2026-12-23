import OrdersControlReweightClosure
import OrdersControlReweightBasis
import OrdersShortLattice

/-!
# Straightening the reweighted lattice

Transport the entire logarithmic lattice to the new basis and straighten
there. The resulting coordinate map is a homeomorphism that preserves
and detects integral points. Its forward direction is filtered.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight
open Sharp.Vertical
set_option autoImplicit false
variable {d s : ℕ} {P : ℕ → Submodule ℚ (VecQ d)}

namespace Chart
variable (B : Chart P s) (G : Model d) (h : Graded (P := P) G) (hc : BCHClosure)

def logGroup : LogGroup d where
  step := s
  w := B.w
  positive := B.positive
  degree := B.degree
  sorted := B.sorted
  mul := B.op G
  assoc := B.op_assoc G
  line := B.op_line G
  law := B.cross_law G h hc

theorem lat : Lat (B.logGroup G h hc) (B.lattice G) where
  zero := by simp [lattice]
  mul := by
    intro x y hx hy
    change B.fromBasis (B.op G x y) ∈ G.logLattice
    rw [op,B.from_to]
    exact G.logLat.mul hx hy
  neg := by
    intro x hx
    change B.fromBasis (-x) ∈ G.logLattice
    rw [map_neg]
    exact G.logLat.neg hx
  denom := B.denominator G
  axes := B.axes G

variable (hP : Antitone P) (hm : ∀ i, G.layerQ i ≤ P i)
  (S : Straightening (B.logGroup G h hc) (B.lattice G))

def homeo : Vec d ≃ₜ Vec d where
  toFun x := S.decode (B.toBasis (G.log x))
  invFun y := G.exp (B.fromBasis (S.encode y))
  left_inv x := by simp only [S.encode_decode,B.from_to,G.exp_log]
  right_inv y := by simp only [G.log_exp,B.to_from,S.decode_encode]
  continuous_toFun := S.decode_continuous.comp
    (B.toBasis.continuous_of_finiteDimensional.comp G.smooth_log.continuous)
  continuous_invFun := G.smooth_exp.continuous.comp
    (B.fromBasis.continuous_of_finiteDimensional.comp S.encode_continuous)

lemma homeo_mul (x y : Vec d) :
    B.homeo G h hc S (G.mul x y) = S.model.mul (B.homeo G h hc S x) (B.homeo G h hc S y) := by
  change S.decode (B.toBasis (G.log (G.mul x y))) = S.model.mul (S.decode _) (S.decode _)
  rw [G.log_mul,← S.decode_mul]
  change _ = S.decode (B.op G (B.toBasis (G.log x)) (B.toBasis (G.log y)))
  rw [op,B.from_to,B.from_to]

lemma homeo_integral (x : Vec d) : integral (B.homeo G h hc S x) ↔ integral x := by
  change integral (S.decode _) ↔ _
  rw [S.decode_integral,lattice,Set.mem_preimage,B.from_to,G.log_mem_logLattice]

include hP in
lemma homeo_level (i : ℕ) (x : Vec d) :
    S.model.level i (B.homeo G h hc S x) ↔ G.log x ∈ realSpace (P i) := by
  change S.model.level i (S.decode _) ↔ _
  rw [S.decode_level]
  exact B.layer hP i (G.log x)

def hom (hP : Antitone P) (hm : ∀ i, G.layerQ i ≤ P i) :
    G.Hom S.model where
  toFun := B.homeo G h hc S
  mul := B.homeo_mul G h hc S
  level i x hx := (B.homeo_level G h hc hP S i x).mpr
    (realSpace_mono (hm i) ((G.log_mem_layerQ i x).mpr hx))
  lattice x := (B.homeo_integral G h hc S x).mpr

end Chart

theorem realize (hc : BCHClosure) : Reweight := by
  intro d G P s hP hend hm h
  have hone : P 1 = ⊤ := top_unique (G.layerQ_one ▸ hm 1)
  obtain ⟨B⟩ := chart_exists P hP hend hone
  let S := (B.lat G h hc).straighten
  exact ⟨S.model,S.step,B.hom G h hc S hP hm,(B.homeo G h hc S).continuous,
    (B.homeo G h hc S).bijective,B.homeo_integral G h hc S,B.homeo_level G h hc hP S⟩

#print axioms Chart.lat
#print axioms Chart.homeo_integral
#print axioms Chart.homeo_level
#print axioms realize
end Cyclic.Orders.Nil.Reweight
