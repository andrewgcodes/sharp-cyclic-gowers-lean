import OrdersDropMetricSpan
import OrdersCoefficientsUses
import NetworkCompareCount

/-! Independent conditional anchors with metric errors and column provenance.
The selected list is fixed before the shift and unary tags are frozen. -/
noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
open Short Counting

variable {I V : Type} [AddCommGroup V] [Module ℚ V]
  {d e n k t L : ℕ} {B : Balls V} {P : Fin e → V} {A : Finset V}

def width (e d : ℕ) := e + 10*d*d
def endBits (n : ℕ) := n + n^30 + 1

def Pass (B : Balls V) (t n : ℕ) (P : Fin e → V) (W : Fin k → V) (D D' : Mat d V) :=
  ∀ z, SmallVec (2^n) z → Thick B t (RBox n P) ((D-D') z) →
    Thick B (t+d*t) (RBox (endBits n) W) (D z)

lemma concat (M : I → Mat d V) (hp : ∀ i, Uses L A (P i)) (hm : ∀ i, Columns L A (M i))
    (E : Finset I) (hc : E.card ≤ 10*d) :
    ∃ W : Fin (width e d) → V, (∀ i, Uses L A (W i)) ∧
      (∀ x b, RBox b P x → RBox b W x) ∧
      ∀ i ∈ E, ∀ z b, SmallVec (2^b) z → RBox b W (M i z) := by
  let J := Fin e ⊕ (E × Fin d)
  have h : Fintype.card J ≤ Fintype.card (Fin (width e d)) := by
    simp only [J,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d hc) e
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : J → V := Sum.elim P (fun p => M p.1.1 (Pi.single p.2 1))
  let W := Function.extend f g (fun _ => 0)
  have he (i) : W (f i) = g i := f.injective.extend_apply _ _ _
  refine ⟨W,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hi
      rw [he]
      rcases a with a|⟨a,j⟩
      · exact hp a
      · exact hm a j
    · rw [show W i = 0 from Function.extend_apply' _ _ _ hi]
      exact Uses.zero _ _
  · let u : Fin e ↪ Fin (width e d) := ⟨fun i => f (.inl i),
      fun _ _ h => Sum.inl.inj (f.injective h)⟩
    exact fun _ _ hx => box_embed u (fun i => he (.inl i)) hx
  · intro a ha z b hz
    let u : Fin d ↪ Fin (width e d) := ⟨fun j => f (.inr (⟨a,ha⟩,j)),fun _ _ h =>
      congrArg Prod.snd (Sum.inr.inj (f.injective h))⟩
    rw [Short.apply_columns]
    exact box_embed u (fun i => he (.inr (⟨a,ha⟩,i))) (box_eval hz _)

def tests (B : Balls V) (t n : ℕ) (P : Fin e → V) (M : I → Mat d V) (a b : I) : Set (X d) :=
  {z | SmallVec (2^n) z ∧ Thick B t (RBox n P) ((M a-M b) z)}

lemma pass_of_cover (hB : Lift.Stable B) (hn : 2 ≤ n) (hd : d ≤ n)
    (M : I → Mat d V) (E : Finset I) (W : Fin k → V)
    (hw : ∀ x b, RBox b P x → RBox b W x)
    (he : ∀ i ∈ E, ∀ z b, SmallVec (2^b) z → RBox b W (M i z))
    (a b : I) (hc : Anchor.covers (tests B t n P M) E a b) :
    Pass B t n P W (M a) (M b) := by
  let S : Set (X d) := {v | ∃ i ∈ E, v ∈ tests B t n P M i b}
  have hs (v : S) : SmallVec (2^n) v.val := by
    obtain ⟨_,_,hv⟩ := v.2
    exact hv.1
  have hD (v : S) : Thick B t (RBox (n^6) W) (M b v.val) := by
    obtain ⟨i,hi,_,hv⟩ := v.2
    have hy := hv.mono le_rfl (fun x hx => hw x n hx)
    have hx : Thick B 0 (RBox n W) (M i v.val) := exact_thick (he i hi _ n (hs v))
    have hh := thick_diff hx hy
    rw [LinearMap.sub_apply,sub_sub_cancel,zero_add] at hh
    exact hh.mono le_rfl (fun _ h => h.mono (test_room hn))
  intro z hz h
  have hv : z ∈ Submodule.span ℚ (Set.range (Subtype.val : S → X d)) := by
    rw [Subtype.range_coe]
    exact hc z ⟨hz,h⟩
  have hh := thick_add (h.mono le_rfl (fun x hx => hw x n hx))
    (span_thick hB hn hd _ hs (M b) hD z hv hz)
  rw [LinearMap.sub_apply,sub_add_cancel] at hh
  exact hh

lemma fibre [Fintype I] (hB : Lift.Stable B) (hn : 2 ≤ n) (hd : d ≤ n)
    (M : I → Mat d V) (hp : ∀ i, Uses L A (P i)) (hm : ∀ i, Columns L A (M i))
    (t : ℕ) :
    ∃ W : Fin (width e d) → V, (∀ i, Uses L A (W i)) ∧
      1/2 * size I ^ 2 ≤ num (fun z : I × I => Pass B t n P W (M z.1) (M z.2)) := by
  by_cases h : Nonempty I
  · obtain ⟨E,hE,hc⟩ := Anchor.select (tests B t n P M) (Law.unif I)
    obtain ⟨W,hW,hw,he⟩ := concat M hp hm E hE
    have hh : 1/2 ≤ pr (fun z : I × I => Pass B t n P W (M z.1) (M z.2)) := by
      apply pr_fubini (fun x y => Pass B t n P W (M x) (M y))
      intro x
      exact (show (1:ℝ)/2 ≤ 9/10 by norm_num).trans
        ((hc x).trans (pr_mono fun y => pass_of_cover hB hn hd M E W hw he x y))
    rw [Cube.le_pr,size_prod,← sq] at hh
    exact ⟨W,hW,hh⟩
  · let : IsEmpty I := not_nonempty_iff.mp h
    have hs : size I = 0 := by simp [size]
    refine ⟨fun _ => 0,fun _ => Uses.zero _ _,?_⟩
    rw [hs,zero_pow (by decide),mul_zero]
    exact num_nonneg _

end Cyclic.Orders.Drop.Metric
end
