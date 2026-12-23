import OrdersPromoteSymmetry
import OrdersPromoteAlphabet

/-! Uniform repair for every split and permutation, with a single
order-dependent constant for all losses and the signed word length. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Cube Finset Moments
open scoped Classical
set_option autoImplicit false

namespace Repair

def permCost (k : ℕ) : ℕ :=
  let a := splitCost k + splitCost k
  let b := matchCost k + 1 + matchCost k
  splits k a + 2^k * (k*(a+b) + orders k * (k*(a+b)))

def permLoss (k : ℕ) : ℝ := repairCost k + 1 + repairCost k

structure Adequate (k C : ℕ) : Prop where
  pos : 1 ≤ C
  split : splitCost k ≤ C
  matchBound : matchCost k ≤ C
  perm : permCost k ≤ C
  letters : volumeN k * volumeN k ≤ C
  mass : repairCost k ≤ C
  anchor : (k:ℝ) * volume k / threshold k ≤ C
  average : 4*((orders k : ℝ) * (k*permLoss k)) ≤ C
  corners : 4*(volume k * (k*permLoss k)) ≤ C

lemma adequate (k : ℕ) : ∃ C : ℕ, Adequate k C := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (repairCost k) (max (k * volume k / threshold k)
    (max (4*((orders k:ℝ)*(k*permLoss k))) (4*(volume k*(k*permLoss k))))))
  let C := m + 1 + splitCost k + matchCost k + permCost k + volumeN k * volumeN k
  have hm' := hm.le.trans (Nat.cast_le.mpr (show m ≤ C by unfold C;omega))
  simp only [max_le_iff] at hm'
  exact ⟨C,by constructor <;> first | (unfold C;omega) | tauto⟩

lemma perm_bound {k D C : ℕ} {H V : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℚ V] {η : ℝ} {r R : Params k H → V}
    (B : Balls V) (hB : Short.Lift.Stable B) (hc : Adequate k C)
    (hη : 0 ≤ η) (hs : C*η ≤ 1)
    (hR : AllSplit B (splitCost k*D) R)
    (ha : pr (fun c => ¬B.near (matchCost k*D) (R c-r c)) ≤ repairCost k*η)
    (σ : Equiv.Perm (Fin k)) (hp : pr (fun c => ¬B.near D (skew r σ c)) ≤ η)
    (c : Params k H) : B.near (C*D) (skew R σ c) := by
  have hd := skew_close B ha σ hp
  rw [show repairCost k*η + η + repairCost k*η = permLoss k*η by unfold permLoss;ring] at hd
  have hu := cutoff _ hc.average hη hs
  have hv := cutoff _ hc.corners hη hs
  simp only [mul_assoc] at hu hv
  have ht := skew_uniform B hB σ (skew_split B hR σ) hd
    (hu.trans_lt (by norm_num)) (hv.trans_lt (by norm_num)) c
  refine B.mono (Nat.mul_le_mul_right D hc.perm) ?_
  convert ht using 1
  simp only [permCost,splits]
  ring

end Repair

open Repair in
theorem cochain_repair (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
      [Module ℚ V] (B : Balls V), Short.Lift.Stable B → ∀ {D : ℕ} {η : ℝ},
      0 ≤ η → C*η ≤ 1 → ∀ r : Params k H → V,
      (∀ i, pr (fun z : Params k H × H =>
        ¬B.near D (r (grow i z.1 z.2) - r z.1 - r (tail i z.1 z.2))) ≤ η) →
      (∀ σ : Equiv.Perm (Fin k), pr (fun c : Params k H =>
        ¬B.near D (r (c.1 ∘ σ,c.2) - r c)) ≤ η) →
      ∃ R : Params k H → V,
        (∀ i c a, B.near (C*D) (R (grow i c a) - R c - R (tail i c a))) ∧
        (∀ (σ : Equiv.Perm (Fin k)) c, B.near (C*D) (R (c.1 ∘ σ,c.2) - R c)) ∧
        pr (fun c => ¬B.near (C*D) (R c - r c)) ≤ C*η ∧
        ∀ c, ShortSum (Set.range r) C (R c) := by
  obtain ⟨C,hc⟩ := adequate k
  refine ⟨C,hc.pos,?_⟩
  intro H V _ _ _ _ B hB D η hη hs r hr hp
  have ht : k * (volume k * η) ≤ threshold k := by
    have hh := (mul_le_mul_of_nonneg_right hc.anchor hη).trans hs
    rw [div_mul_eq_mul_div,div_le_iff₀ (threshold_pos _),one_mul,mul_assoc] at hh
    exact hh
  obtain ⟨R,hR,ha,hword⟩ := Repair.round B (r := r) (D := D) hη hr ht
  refine ⟨R,fun i c a => B.mono (Nat.mul_le_mul_right D hc.split) (hR i c a),
    fun σ c => perm_bound B hB hc hη hs hR ha σ (hp σ) c,?_,
    fun c => (hword c).mono hc.letters⟩
  refine (pr_mono ?_).trans (ha.trans (mul_le_mul_of_nonneg_right hc.mass hη))
  exact fun _ hh h => hh (B.mono (Nat.mul_le_mul_right D hc.matchBound) h)

#print axioms cochain_repair
#print axioms alphabet_repair
end Cyclic.Orders.Agreement
end
