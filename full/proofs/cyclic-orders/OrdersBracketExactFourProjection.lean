import OrdersBracketExactFourChart
import OrdersBracketExactFourRechartDefs
import OrdersGowersNearFourPredict

/-! A predictor enlargement is only used to find witnesses. The
coordinate projection preserves the original local difference span. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable [NeZero p] {Y : ZMod p → Vec r} {S : ZMod p → Prop}

variable {W : ZMod p → Vec s}

omit [NeZero p] in
lemma project_span (π : Vec s →ₗ[ℝ] Vec r) (hπ : ∀ x, π (W x) = Y x)
    (hb : ∀ x, ‖π x‖ ≤ ‖x‖) {u : Vec s} (hu : u ∈ localSpan S W m) :
    π u ∈ localSpan S Y m := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,ha,hb',h,rfl⟩ := hx
    have ht := (hb _).trans h
    rw [map_sub,hπ,hπ] at ht ⊢
    exact Submodule.subset_span ⟨a,b,ha,hb',ht,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [map_zsmul]; exact Submodule.smul_mem _ c h

omit [NeZero p] in
def Chart.project (D : Chart m n S W W) (π : Vec s →ₗ[ℝ] Vec r)
    (hπ : ∀ x, π (W x) = Y x) (hb : ∀ x, ‖π x‖ ≤ ‖x‖) : Chart m n S Y W where
  q := D.q
  lower := D.lower
  upper := D.upper
  b i := π (D.b i)
  T := D.T
  z := D.z
  read := D.read
  bound := D.bound
  small x := by
    have h := project_span π hπ hb (D.small x)
    simpa only [map_nsmul,map_sub,hπ,combine_apply,map_sum,map_zsmul] using h

def front (r s : ℕ) : Vec (r+s) →ₗ[ℝ] Vec r where
  toFun x i := x (i.castAdd s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma front_le (x : Vec (r+s)) : ‖front r s x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    norm_le_pi_norm x (i.castAdd s)

theorem project_chart (hW : Lifts n W) (hs : StableGrid n W) (hS : eps n ≤ Cube.pr S)
    (π : Vec s →ₗ[ℝ] Vec r) (hπ : ∀ x, π (W x) = Y x)
    (hb : ∀ x, ‖π x‖ ≤ ‖x‖) (m : ℕ) : Nonempty (Chart m n S Y W) := by
  obtain ⟨D⟩ := chart hW hs hS m
  exact ⟨D.project π hπ hb⟩

theorem projected {S : ZMod p × ZMod p → Prop} (h : eps n ≤ Cube.pr S) :
    eps n ≤ Cube.pr (fun a => ∃ x, S (a,x)) ∧
    eps n ≤ Cube.pr (fun x => ∃ a, S (a,x)) := by
  constructor
  · have ht := Cube.pr_mono (P := S)
      (Q := fun z : ZMod p × ZMod p => ∃ x, S (z.1,x)) (fun z hz => ⟨z.2,hz⟩)
    rw [Cube.pr_pair_rev (fun a (_ : ZMod p) => ∃ x, S (a,x)),Law.avg_const] at ht
    exact h.trans ht
  · have ht := Cube.pr_mono (P := S)
      (Q := fun z : ZMod p × ZMod p => ∃ a, S (a,z.2)) (fun z hz => ⟨z.1,hz⟩)
    rw [Cube.pr_pair (fun (_ : ZMod p) x => ∃ a, S (a,x)),Law.avg_const] at ht
    exact h.trans ht

theorem enlarge (A : ℕ) (hA : 1 ≤ A) : ∃ C : ℕ, A ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p r : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {Y : ZMod p → Vec r}, Lifts (A*n) Y → ∀ {S : ZMod p → Prop}, eps (A*n) ≤ Cube.pr S →
    ∀ m : ℕ, ∃ s : ℕ, ∃ W : ZMod p → Vec s, Lifts (C*n) W ∧ Extends Y W ∧
      Nonempty (Chart m (C*n) S Y W) := by
  obtain ⟨B,hB,H⟩ := stable_grid A hA
  refine ⟨A+B,Nat.le_add_right _ _,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := H n hn
  refine ⟨R,?_⟩
  intro p r _ hp Y hY S hS m
  obtain ⟨s,W,hW,hw,he⟩ := hR hp Y hY
  have ht : B*n ≤ (A+B)*n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hu : ∀ x, front r s (W x) = Y x := fun x => funext (he x)
  have h' : Lifts ((A+B)*n) W := {
    size := hW.size.trans ht
    bound := fun x i => (hW.bound x i).trans (pow_le_pow_right₀ (by norm_num) ht)
    character := hW.character
    regular := (show (Cube.values (defect W)).card ≤ 2^(B*n) from hW.regular).trans
      (Nat.pow_le_pow_right (by decide) ht) }
  have hs : StableGrid ((A+B)*n) W := by
    obtain ⟨E,hE,he⟩ := hw
    exact ⟨E,(eps_le ht).trans hE,fun x hx y hy v hv hl =>
      he x hx y hy v hv (hl.trans (eps_le ht))⟩
  have hS' := (eps_le (Nat.mul_le_mul_right n (Nat.le_add_right A B))).trans hS
  exact ⟨_,W,h',⟨front r s,hu⟩,project_chart h' hs hS' _ hu front_le m⟩

#print axioms project_chart
#print axioms projected
#print axioms enlarge
end Rechart
end Cyclic.Orders.NearFour.Exact
end
