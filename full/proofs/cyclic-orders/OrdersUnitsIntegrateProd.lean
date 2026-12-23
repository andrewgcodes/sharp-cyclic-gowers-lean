import OrdersUnitsIntegration
import OrdersShortLie
import OrdersShortLieFlow

noncomputable section
namespace Cyclic.Orders.Nil
open Cyclic.Orders.Nil.Units Filter Topology
set_option autoImplicit false

def Units.Integration.prod {E H F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group K] [TopologicalSpace K] (D : Integration E H) (C : Integration F K) :
    Integration (E × F) (H × K) where
  exp := D.exp.prodCongr C.exp
  zero := Prod.ext D.zero C.zero
  neg x := Prod.ext (D.neg x.1) (C.neg x.2)
  nat n x := Prod.ext (D.nat n x.1) (C.nat n x.2)
  trotter x y := (D.trotter x.1 y.1).prodMk_nhds (C.trotter x.2 y.2)
  layer n := (D.layer n).prod (C.layer n)
  base x := ⟨D.base x.1,C.base x.2⟩
  finite := by
    obtain ⟨k,hk⟩ := D.finite
    obtain ⟨l,hl⟩ := C.finite
    exact ⟨max k l,fun n hn x hx =>
      Prod.ext (hk n (le_of_max_le_left hn) _ hx.1) (hl n (le_of_max_le_right hn) _ hx.2)⟩
  anti _ _ h _ hx := ⟨D.anti h hx.1,C.anti h hx.2⟩
  mul n x hx y hy := ⟨D.mul n x.1 hx.1 y.1 hy.1,C.mul n x.2 hx.2 y.2 hy.2⟩
  br x y := (D.br x.1 y.1,C.br x.2 y.2)
  higher n x y hy := ⟨D.higher n x.1 y.1 hy.1,C.higher n x.2 y.2 hy.2⟩
  adj x y := (D.adj x.1 y.1,C.adj x.2 y.2)
  adj_exp x y := Prod.ext (D.adj_exp x.1 y.1) (C.adj_exp x.2 y.2)
  adj_deriv x y t := (D.adj_deriv x.1 y.1 t).prodMk (C.adj_deriv x.2 y.2 t)

namespace Model
variable {d : ℕ} (G : Model d)

def expChart : Vec d ≃ₜ G.Point where
  toFun x := G.ofVec (G.exp x)
  invFun x := G.log (G.ofVec.symm x)
  left_inv := G.log_exp
  right_inv := G.exp_log
  continuous_toFun := G.smooth_exp.continuous
  continuous_invFun := G.smooth_log.continuous

theorem trotter (x y : Vec d) :
    Tendsto (fun n : ℕ => (G.expChart ((n:ℝ)⁻¹ • x) *
      G.expChart ((n:ℝ)⁻¹ • y))^n) atTop (𝓝 (G.expChart (x+y))) := by
  refine ((G.expChart.continuous.tendsto _).comp (G.contracted_limit x y)).congr'
    (Eventually.of_forall fun n => ?_)
  change G.ofVec (G.exp ((n:ℝ) • G.logMul _ _)) = _
  rw [G.exp_nat,G.exp_logMul,G.ofVec_pow]
  rfl

def integration : Integration (Vec d) G.Point where
  exp := G.expChart
  zero := G.exp_zero
  neg := G.exp_neg
  nat n x := (congrArg G.ofVec (G.exp_nat x n)).trans (G.ofVec_pow _ _)
  trotter := G.trotter
  layer n := realSpace (G.layerQ n)
  base x := (G.mem_layerQ _ _).mpr (G.level_one x)
  finite := ⟨G.step+1,fun n hn x hx => G.level_end (G.level_mono hn ((G.mem_layerQ n _).mp hx))⟩
  anti _ _ h x hx := (G.mem_layerQ _ _).mpr (G.level_mono h ((G.mem_layerQ _ _).mp hx))
  mul := by
    intro n x hx y hy
    change G.log (G.mul (G.exp x) (G.exp y)) ∈ realSpace _
    rw [G.log_mem_layerQ]
    exact G.level_mul ((G.exp_level x _).mpr ((G.mem_layerQ _ _).mp hx))
      ((G.exp_level y _).mpr ((G.mem_layerQ _ _).mp hy))
  br := fun x y => extendC G.bracketQ x y
  higher := by
    intro n x y hy
    rw [G.mem_layerQ,Nat.add_comm]
    exact G.bracket_level (G.level_one _) ((G.mem_layerQ _ _).mp hy)
  adj := fun x y => G.adj (G.exp x) y
  adj_exp := by
    intro x y
    change G.exp (G.adj (G.exp x) y) = G.mul (G.mul (G.exp x) (G.exp y)) (G.inv (G.exp x))
    rw [G.adj_apply,G.exp_log]
  adj_deriv := G.adj_deriv_at

#print axioms integration
end Model
end Cyclic.Orders.Nil
end
