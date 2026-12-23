import OrdersDenomQuotLaw
import OrdersCoordLogGroup
import OrdersShortLatticeDefs

/-! Strict quotient homomorphisms. The linear projection in logarithmic
coordinates has a smooth section on every filtration level. Surjectivity
on the actual lattice follows separately from straightening its image. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ}

open scoped ContDiff
namespace QuotBasis
variable {W : Submodule ℚ (VecQ d)} (P : QuotBasis W e)

variable (G : Model d) (h : G.ideal W)

abbrev target := P.quotient G.logGroup h
abbrev lattice := P.proj '' G.logLattice

theorem target_lat : Lat (P.target G h) (P.lattice G) :=
  P.map_lat G.logGroup h G.logLat

variable (S : Straightening (P.target G h) (P.lattice G))

def hom : G.Hom S.model where
  toFun x := S.decode (P.proj (G.log x))
  mul x y := by
    rw [G.log_mul,← S.decode_mul]
    exact congrArg S.decode (P.projected G.logGroup h _ _)
  level n x hx := (S.decode_level n _).mpr
    (P.quotient_level G.logGroup h n _ ((G.log_level x n).mpr hx))
  lattice x hx := (S.decode_integral _).mpr ⟨G.log x,(G.log_mem_logLattice x).mpr hx,rfl⟩

theorem hom_apply (x : Vec d) :
    (P.hom G h S).toFun x = S.decode (P.proj (G.log x)) := rfl

theorem encoded (x : Vec d) :
    S.encode ((P.hom G h S).toFun x) = P.proj (G.log x) := S.encode_decode _

theorem hom_smooth : ContDiff ℝ ∞ (P.hom G h S).toFun :=
  S.decode_smooth.comp (P.proj.toContinuousLinearMap.contDiff.comp G.smooth_log)

def lifting (x : Vec e) := G.exp (P.lift (S.encode x))

theorem lifting_smooth : ContDiff ℝ ∞ (P.lifting G h S) :=
  G.smooth_exp.comp (P.lift.toContinuousLinearMap.contDiff.comp S.encode_smooth)

@[simp] theorem hom_lifting (x : Vec e) :
    (P.hom G h S).toFun (P.lifting G h S x) = x := by
  rw [hom_apply,lifting,G.log_exp,proj_lift,S.decode_encode]

theorem lifting_level (n : ℕ) (x : Vec e) (hx : S.model.level n x) :
    G.level n (P.lifting G h S x) :=
  (G.exp_level _ _).mpr (P.level_lift G.logGroup h n _ ((S.encode_level n x).mpr hx))

theorem strict : Model.Strict (P.hom G h S) where
  cont := (P.hom_smooth G h S).continuous
  onto n x hx := ⟨_,P.lifting_level G h S n x hx,P.hom_lifting G h S x⟩
  lattice x hx := by
    obtain ⟨z,hz,he⟩ := (S.encode_integral x).mpr hx
    refine ⟨G.exp z,hz,?_⟩
    rw [hom_apply,G.log_exp,he,S.decode_encode]

theorem hom_zero (x : Vec d) :
    (P.hom G h S).toFun x = 0 ↔ G.log x ∈ realSpace W := by
  rw [← P.kernel,LinearMap.mem_ker,hom_apply]
  constructor
  · intro he
    rw [← S.encode_decode (P.proj (G.log x)),he,S.encode_zero]
  · intro he
    rw [he,S.decode_zero]

theorem hom_eq (x y : Vec d) :
    (P.hom G h S).toFun x = (P.hom G h S).toFun y ↔ G.log x - G.log y ∈ realSpace W := by
  rw [← P.proj_eq]
  exact ⟨fun he => by rw [← P.encoded G h S x,← P.encoded G h S y,he],
    fun he => by rw [hom_apply,hom_apply,he]⟩

theorem factor_of_chart (S : Straightening (P.target G h) (P.lattice G)) : G.Factor W :=
  ⟨e,S.model,S.step,P.dim_eq,P.hom G h S,P.strict G h S,P.hom_zero G h S⟩

#print axioms target_lat
#print axioms strict
#print axioms hom_zero
#print axioms factor_of_chart
end QuotBasis
end Cyclic.Orders.Nil
end
