import OrdersControlNearPair
import OrdersControlNearScale

/-!
# Rank from the one-face comparison

The high-trace vertex determines a unit vector. Every other vertex
passes its scalar tail estimate in that direction outside a small
exceptional set. An alternating face relation now forces the high-trace
vertex itself to be bounded.
-/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {d k n R C₀ : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
  {ν : Law (Params d H)} {K e : ℝ}

def Probes (ν : Law (Params d H)) (Z : Word d → H → WhiteSpace R) (K e : ℝ) : Prop :=
  ∀ v, ‖v‖ = 1 → ∀ i,
    (∀ t : ℝ, 0 ≤ t → ν.probability (fun ω =>
      K*(1+t)^(e/2) < |⟪v,Z i (slot i ω)⟫|) ≤ Real.exp (-t)) ∧
    ν.avg (fun ω => ⟪v,Z i (slot i ω)⟫^4) ≤ K

lemma outside_event {Ω : Type} [Fintype Ω] (μ : Law Ω) {A B : Ω → Prop}
    (h : μ.probability B < μ.probability A) :
    ∃ ω, 0 < μ.mass ω ∧ A ω ∧ ¬ B ω := by
  by_contra! hn
  exact h.not_ge (μ.avg_mono fun ω hω => by
    by_cases he : A ω
    · simp [he,hn ω hω he]
    rw [if_neg he]
    split <;> norm_num)

lemma witness (hn : 2 ≤ n) (hK : 0 < K) (hkl : ν.KL (Law.unif _) ≤ (C₀:ℝ)*n)
    {Z : Word d → H → WhiteSpace R} (hz : Probes ν Z K e)
    (i : Word d) (hp : 1/(4*K) ≤ ν.probability (fun ω => (R:ℝ)/2 ≤ ‖Z i (slot i ω)‖^2)) :
    ∃ ω, 0 < ν.mass ω ∧ (R:ℝ)/2 ≤ ‖Z i (slot i ω)‖^2 ∧
      ¬∃ j, exceptional Z (K*(1+budget K C₀ (Fintype.card (Word d))*n)^(e/2)) i j ω := by
  let t := budget K C₀ (Fintype.card (Word d))*n
  have ht : 0 < t := mul_pos (budget_pos hK _ _) (Nat.cast_pos.mpr (by omega))
  have hu := union_exception (ν := ν) Z (show 0 ≤ K*(1+t)^(e/2) by positivity) ht.le
    (fun v hv j => (hz v hv j).1 t ht.le)
    (show 0 ≤ (C₀:ℝ)*n + 1 by positivity) (add_le_add hkl le_rfl) i
  refine outside_event ν (lt_of_lt_of_le ?_ hp)
  apply lt_of_mul_lt_mul_left _ ht.le
  exact hu.trans_lt (budget_spare hK hn _ _)

theorem near_rank (hd : k+1 ≤ d) (hn : 2 ≤ n) (hK : 0 < K)
    (hkl : ν.KL (Law.unif _) ≤ (C₀:ℝ)*n) {Z : Word d → H → WhiteSpace R}
    (ht : (𝔼 i, ν.avg (fun ω => ‖Z i (slot i ω)‖^2)) = (R:ℝ))
    (hl : ∀ v ω, 0 < ν.mass ω → low (k+1) (fun i => ⟪v,Z i (slot i ω)⟫))
    (hz : Probes ν Z K e) :
    (R:ℝ)/2 ≤ ((Fintype.card (Word d):ℝ) *
      (K*(1+budget K C₀ (Fintype.card (Word d))*n)^(e/2)))^2 := by
  by_cases hR : R = 0
  · rw [hR,Nat.cast_zero,zero_div];exact sq_nonneg _
  obtain ⟨i,hi⟩ := large_vertex ν (fun i ω => Z i (slot i ω)) hK
    (Nat.pos_of_ne_zero hR) ht (fun v hv j => (hz v hv j).2)
  obtain ⟨ω,hω,he,hgood⟩ := witness hn hK hkl hz i hi
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) (face_probe hd hl i hω hgood) 2)

#print axioms witness
#print axioms near_rank
end Cyclic.Orders.Near
