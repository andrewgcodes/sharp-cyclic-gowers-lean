import OrdersReturnMetric
import OrdersReturnMetricBudget

/-! Metric chain-return §§5–7. Move a single prefix coordinate into
the tail, invoke only the shorter-prefix induction hypothesis, return
across one collision, and combine the lists with polynomial bit cost. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Denom.Exact
variable {e j c : ℕ}

lemma transformed (hc : 1 ≤ c) (ih : TableAt m (r+1) c)
    (hn : 2 ≤ n) (hl : n ≤ L) {B : Balls V} (hB : Short.Lift.Stable B)
    {A : Finset V} (hA : A.card ≤ 2^L) {F : H → Tab m r H V}
    {W : Fin e → V} {T : Tab m r H (Fin j → ℚ)} {S : H → Prop} {M : H → (Fin j → ℚ) →ₗ[ℚ] V}
    (h9 : Eq9 B A t n L F W T S M) :
    ∃ (a : ℕ) (U : Fin a → V) (G : Tab m (r+1) H V),
      a ≤ room m c L ∧ (∀ i, Uses (room m c L) A (U i)) ∧
      Err m (r+1) (c*(cross m*n)) (Thick B (room m c L*t) (RBox (room m c L) U)) G ∧
      eps (c*(cross m*n)) ≤ pr (fun z : Steps m H × H =>
        S z.2 ∧ ∀ x y, G z.1 x (Fin.cons z.2 y) = M z.2 (T z.1 x y)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,h₉,h₁₀⟩ := room_estimates (m := m) hn hl hc
  obtain ⟨D,hD,hd,hs⟩ := controlled_alphabet m (hn.trans hl) hA
  have hx (p a x z) (_ : S a) : M a (T p x z) ∈ D :=
    hD _ ((h9.cols a).eval (hn.trans hl) h9.dim (h9.code.2.2 p x z))
  obtain ⟨G,hG,hg,hmem⟩ := from_eq9 hn h9 D hx
  have hw (i) : W i ∈ alphabet D (m+1) :=
    alphabet_mem (hD _ ((h9.sources i).mono (Nat.le_self_pow (by decide) _))) _
  have ht : Table m (r+1) (cross m*n) (prep m L) (Thick B (prep m L*t) (RBox (prep m L) W)) G :=
    hG.mono le_rfl h₃ (fun _ hv => (from_combined hv).mono
      (Nat.mul_le_mul_right t h₂) (fun _ hy => hy.mono h₄))
  obtain ⟨a,U,ha,hu,he⟩ := ih (hn.trans h₉) h₂ (h9.width.trans h₁) B hB
    (alphabet D (m+1)) G W hd hmem hw ht
  refine ⟨a,U,G,ha.trans h₅,fun i => ((hu i).bind hs).mono h₇,
    he.mono le_rfl ?_,(eps_le h₁₀).trans hg⟩
  intro v hv
  exact hv.mono (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h₆)
    (fun _ hy => hy.mono h₅)

theorem shift (m r : ℕ) (h : TableReturn m (r+1)) :
    ∃ c : ℕ, 1 ≤ c ∧ ShiftAt m r c := by
  obtain ⟨c,hc,ih⟩ := h
  obtain ⟨b,hb⟩ := budget m c
  let C := rate m c + b + 1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L t d e j hn hl hd H V _ _ _ _ B hB A F P hA _hmem hp hF W T S M h9
  obtain ⟨a,U,G,ha,hu,hG,hg⟩ := transformed hc ih hn hl hB hA h9
  let q := room m c L
  let i := c*(cross m*n)
  obtain ⟨_,_,_,_,_,_,_,h₈,h₉,h₁₀⟩ := room_estimates (m := m) hn hl hc
  have hni : n ≤ i := h₉.trans h₁₀
  have hqt : t ≤ q*t := Nat.le_mul_of_pos_left t (by unfold q; omega)
  have enlarge {f : ℕ} {R : Fin f → V} (x) (hx : Thick B t (RBox L R) x) :
      Thick B (q*t) (RBox q R) x := hx.mono hqt (fun _ hy => hy.mono h₈)
  obtain ⟨d',Y,hY,hy,he⟩ := bundle (hn.trans hni) B A (hd.trans h₈)
    (h9.width.trans h₈) ha (h9.dim.trans h₈)
    (fun i => Uses.of_mem (by omega : 1 ≤ room m c L) (hp i))
    (fun i => (h9.sources i).mono h₈) hu
    (hF.mono hni le_rfl enlarge) hG (h9.code.1.mono hni)
    (fun p x z => (h9.code.2.2 p x z).bits_mono h₈) M S
    (fun a => (h9.cols a).mono h₈) (fun a h => (h9.fit a h).mono hni enlarge) hg
  have hrate : finishCost m*i ≤ C*n := by
    unfold i
    rw [← mul_assoc c,← mul_assoc]
    exact Nat.mul_le_mul_right _ (show rate m c ≤ C by unfold C; omega)
  have hout : out m i q ≤ L^C :=
    (out_mono (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (cross m) hl)) m q).trans
      ((hb L (hn.trans hl)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega)))
  exact ⟨d',Y,hY.trans hout,fun j => (hy j).mono hout,
    he.mono hrate (fun _ hv => hv.mono (Nat.mul_le_mul_right _ hout) (fun _ h => h.mono hout))⟩

#print axioms transformed
#print axioms shift
end Cyclic.Orders.Return.Metric
end
