import OrdersUnitsIntegrate
import OrdersUnitsIntegrateProd

/-! Integration on subalgebras and on graphs of Lie homomorphisms.
A real graph lives in the product of the two exponential charts.
Rational bracket identities extend by linearity in each slot. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Sharp.Vertical
set_option autoImplicit false
variable {d e : ℕ} (G : Model d) {W : Submodule ℝ (Vec d)}

theorem logMul_mem (h : ∀ x ∈ W, ∀ y ∈ W, extendC G.bracketQ x y ∈ W)
    {x y : Vec d} (hx : x ∈ W) (hy : y ∈ W) : G.logMul x y ∈ W :=
  G.integration.integrate W h hx hy

theorem map_logMul (J : Model e) (f : Vec d →ₗ[ℝ] Vec e)
    (h : ∀ x ∈ W, ∀ y ∈ W, extendC G.bracketQ x y ∈ W ∧
      f (extendC G.bracketQ x y) = extendC J.bracketQ (f x) (f y))
    {x y : Vec d} (hx : x ∈ W) (hy : y ∈ W) :
    f (G.logMul x y) = J.logMul (f x) (f y) := by
  let S := W.prod (⊤ : Submodule ℝ (Vec e)) ⊓ f.graph
  let D := G.integration.prod J.integration
  have hs : ∀ a ∈ S, ∀ b ∈ S, D.br a b ∈ S := by
    rintro ⟨a,c⟩ ⟨⟨ha,_⟩,he⟩ ⟨b,d'⟩ ⟨⟨hb,_⟩,he'⟩
    change c = f a at he
    change d' = f b at he'
    subst c d'
    exact ⟨⟨(h _ ha _ hb).1,Submodule.mem_top⟩,(h _ ha _ hb).2.symm⟩
  have hx' : (x,f x) ∈ S := ⟨⟨hx,Submodule.mem_top⟩,rfl⟩
  have hy' : (y,f y) ∈ S := ⟨⟨hy,Submodule.mem_top⟩,rfl⟩
  exact ((f.mem_graph_iff _).mp (D.integrate S hs hx' hy').2).symm

variable {V : Submodule ℚ (VecQ d)}

theorem bracket_real_of_rat (h : ∀ x ∈ V, ∀ y ∈ V, G.bracketQ x y ∈ V)
    {x y : Vec d} (hx : x ∈ realSpace V) (hy : y ∈ realSpace V) :
    extendC G.bracketQ x y ∈ realSpace V := by
  let B := extendC G.bracketQ
  suffices h' : realSpace V ≤ (realSpace V).comap (B x) from h' hy
  apply realSpace_le
  intro v hv
  suffices h' : realSpace V ≤ (realSpace V).comap (B.flip (realQ v)) from h' hx
  apply realSpace_le
  intro u hu
  change extendC G.bracketQ (realQ u) (realQ v) ∈ realSpace V
  rw [extendC_apply]
  exact realSpace_mem (h _ hu _ hv)

theorem logMul_mem_rat (h : ∀ x ∈ V, ∀ y ∈ V, G.bracketQ x y ∈ V)
    {x y : Vec d} (hx : x ∈ realSpace V) (hy : y ∈ realSpace V) :
    G.logMul x y ∈ realSpace V :=
  G.logMul_mem (fun _ a _ b => G.bracket_real_of_rat h a b) hx hy

theorem map_logMul_rat (J : Model e) (q : VecQ d →ₗ[ℚ] VecQ e)
    (h : ∀ x ∈ V, ∀ y ∈ V, G.bracketQ x y ∈ V ∧
      q (G.bracketQ x y) = J.bracketQ (q x) (q y))
    {x y : Vec d} (hx : x ∈ realSpace V) (hy : y ∈ realSpace V) :
    extendQ q (G.logMul x y) = J.logMul (extendQ q x) (extendQ q y) := by
  refine G.map_logMul J _ ?_ hx hy
  intro a ha b hb
  refine ⟨G.bracket_real_of_rat (fun _ h₁ _ h₂ => (h _ h₁ _ h₂).1) ha hb,?_⟩
  let f := extendQ q
  let B := extendC G.bracketQ
  let C := extendC J.bracketQ
  suffices he : realSpace V ≤ (f.comp (B a) - (C (f a)).comp f).ker from
    sub_eq_zero.mp (LinearMap.mem_ker.mp (he hb))
  apply realSpace_le
  intro v hv
  suffices he : realSpace V ≤ (f.comp (B.flip (realQ v)) - (C.flip (f (realQ v))).comp f).ker from
    LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (he ha))
  apply realSpace_le
  intro u hu
  apply LinearMap.mem_ker.mpr
  change extendQ q (extendC G.bracketQ (realQ u) (realQ v)) -
    extendC J.bracketQ (extendQ q (realQ u)) (extendQ q (realQ v)) = 0
  rw [extendC_apply,extendQ_apply,extendQ_apply,extendQ_apply,extendC_apply,
    (h _ hu _ hv).2,sub_self]

#print axioms logMul_mem
#print axioms logMul_mem_rat
#print axioms map_logMul_rat
end Cyclic.Orders.Nil.Model
end
