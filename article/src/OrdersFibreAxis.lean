import OrdersFibreGraph
import GowersPrime

/-! From padded agreements and a geometric partition to positive fibre
averaging. The geometry is only tested along one fixed fibre at a time. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

variable {n C M : ℕ} {τ γ J L : ℝ} {D : DistFn p (d+1) → Prop}

/-- Explicit interface to agreement and the same-fibre metric estimate.
Agreement is on the padded space, with density measured in that space.
The orbit on a slice is common to all the fibres in that slice. -/
def AxisInput (h : d ≤ r) (D : DistFn p (d+1) → Prop) (C n : ℕ) : Prop :=
  ∀ (i : Fin (d+1)) (A : X p d → Prop) (ξ : X p d → ZMod p) (q : X p r → ℝ),
    Lifted (ξ ∘ front h) q →
    liftFloor (r+1) (bit n) ≤ Cube.pr (exactCube (d := r+1) (A ∘ front h) q) →
    ∃ B : X p r → Prop, (∀ b, B b → A (front h b)) ∧ bit (n*C) ≤ Cube.pr B ∧
      ∀ t : X p r, front h t = 0 → ∃ ρ, D ρ ∧
        ∀ a, B (extend h a + t) → ∀ y y',
          |cosine (ξ a) y - cosine (ξ a) y'| ≤ ρ (axis i a y) (axis i a y')

def collisionOK (p r n : ℕ) :=
  (Nat.choose (2^(r+1)) 2 : ℝ) / (p:ℝ)^r ≤ deltaGraph (r+1) (bit n) / 2

def gain (C : ℕ) := (C+9)*2

theorem selector {f : ZMod p → ℝ} (hf : unit f) {V : X p (d+1) → ℝ} (hV : unit V)
    (i : Fin (d+1)) {h : d ≤ r} (hD : AxisInput h D C n) (hp : collisionOK p r n)
    (hc : bit n ≤ ip (S f) V) :
    ∃ (v : X p (d+1) → ℝ) (ρ : DistFn p (d+1)), D ρ ∧ unit v ∧
      bit (n*C) * (bit n)^3 / 32 ≤ ip v V ∧
      ∀ a y y', |v (axis i a y) - v (axis i a y')| ≤ ρ (axis i a y) (axis i a y') ∨
        v (axis i a y) = v (axis i a y') := by
  obtain ⟨A,ξ,hA,hξ⟩ := choose_graph i hf hV (bit_pos n) hc
  obtain ⟨q,hq,hcount⟩ := padded_graph h hf (bit_pos _).le hA (fun a ha => (hξ a ha).1) hp
  obtain ⟨B,hB,hb,hd⟩ := hD i A ξ q hq hcount
  obtain ⟨t,ht,hbt⟩ := freeze h B
  obtain ⟨ρ,hρ,hl⟩ := hd t ht
  let U := fun a => B (extend h a + t)
  have ha (a) (hu : U a) : A a := by simpa [ht] using hB _ hu
  refine ⟨selected i f U ξ,ρ,hρ,selected_unit i hf U ξ,?_,?_⟩
  · rw [selected_ip, show bit (n*C) * bit n ^ 3 / 32 =
        bit (n*C) * (bit n ^ 2 / 16 * (bit n / 2)) by ring]
    have h0 := bit_pos n
    apply le_trans (mul_le_mul_of_nonneg_right (hb.trans hbt) (by positivity))
    rw [pr_expect, expect_mul]
    refine expect_le_expect fun a _ => ?_
    by_cases hu : U a
    · rw [if_pos hu, if_pos hu, one_mul]
      have hw := hξ a (ha a hu)
      exact mul_le_mul hw.1 hw.2 (by positivity) (mass_nn _ _ _)
    · simp [U] at hu
      simp [U,hu]
  · intro a y y'
    rw [selected_axis,selected_axis]
    by_cases hu : U a
    · left
      rw [if_pos hu, if_pos hu, ← mul_sub, abs_mul, abs_of_nonneg (mass_nn _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mass_le hf _ _)).trans (hl a hu y y')
    · exact Or.inr (by simp [hu])

lemma bit_succ (j : ℕ) : bit (j+1) = bit j / 2 := by
  rw [bit,bit,pow_succ,div_mul_eq_div_div]

lemma selector_floor (n C : ℕ) :
    bit (n*C+3*n+5) = bit (n*C) * bit n ^ 3 / 32 := by
  change rate 2 _ = rate 2 _ * rate 2 _ ^ 3 / 32
  rw [rate_mul,rate_mul,mul_comm 3 n,rate_pow]
  norm_num [rate]
  ring

theorem one_axis {f : ZMod p → ℝ} (hf : unit f) {V : X p (d+1) → ℝ} (hV : unit V)
    (i : Fin (d+1)) {h : d ≤ r} (hD : AxisInput h D C n) (hp : collisionOK p r n)
    (hn : 1 ≤ n) (hc : bit n ≤ ip (S f) V)
    (hγ : 0 ≤ γ) (hsmall : γ ≤ bit (n*(C+9))) (hτ : 0 < τ) (hJ : J*τ ≤ γ^2/4)
    (hpart : Partitions D (γ/2) J L) :
    ∃ P : Panel p (d+1), Panel.Good D J L P ∧
      bit (n*gain C) ≤ ip V (op P.W τ i V) := by
  obtain ⟨v,ρ,hρ,hv,hs,hl⟩ := selector hf hV i hD hp hc
  obtain ⟨W,hw,hd,hL⟩ := hpart ρ hρ
  have he : err v (op W τ i v) ≤ γ^2 := by
    apply op_smooth W i v hτ hγ ((mul_le_mul_of_nonneg_right hw hτ.le).trans hJ) hv
    intro a y z j hy hz
    rcases hl a y z with h₁|h₁
    · exact h₁.trans (hd _ _ j hy hz)
    · rw [h₁,sub_self,abs_zero]; positivity
  have hb := ip_error hV he hγ
  rw [ip_comm V v,op_symmetric] at hb
  rw [← selector_floor] at hs
  have ht := bit_mono (show n*C+3*n+5+1 ≤ n*(C+9) by rw [Nat.mul_add]; omega)
  rw [bit_succ] at ht
  have hu : bit (n*(C+9)) ≤ ip v (op W τ i V) := by linarith only [hb,hs,ht,hsmall]
  refine ⟨⟨ρ,W⟩,⟨hρ,hw,hL⟩,?_⟩
  rw [gain,← Nat.mul_assoc,← bit_pow]
  exact (pow_le_pow_left₀ (bit_pos _).le hu 2).trans
    ((ip_sq hv _).trans (op_positive _ _ _ hτ))

#print axioms selector
#print axioms one_axis
end Cyclic.Orders.Fibre
end
