import NetworkStep

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

variable {A : Finset V} {R : Rel H d} {U : H → Fin d → V} {P : Fin k → V}
variable {B C K K' : Finset H}

omit [AddCommGroup H] [Fintype H] in
lemma Keeps.mono (h : Keeps n U P K) (e : K' ⊆ K) : Keeps n U P K' :=
  fun _ hz => h _ (e hz)

def budget (n j : ℕ) := width n + j * (4 * (width n * width n))

omit [Fintype H] in
lemma budget_succ {j : ℕ} {r : H} (hk : K.card ≤ budget n j)
    (hb : B.card ≤ width n) (hc : C.card ≤ width n) :
    (K ∪ (edges 0 B C ∪ edges r B C)).card ≤ budget n (j+1) := by
  have h₀ (x : H) : (edges x B C).card ≤ 2 * (width n * width n) :=
    (edges_card x B C).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hc))
  refine (card_union_le _ _).trans ((Nat.add_le_add hk
    ((card_union_le _ _).trans (Nat.add_le_add (h₀ _) (h₀ _)))).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

lemma choose_parents (hn : 2 ≤ n) (hd : d ≤ n) (hr : Robust n R)
    (a : Fin (n+10) → H) (J : Finset (Fin (n+10))) (i : Fin (n+10)) (hi : i ∉ J)
    (hb : B.card ≤ width n) :
    ∃ C : Finset H, C.card ≤ width n ∧ ∀ t ∈ sums a J, ∀ r ∈ ({0,a i} : Finset H),
      ∀ b ∈ B, Complete R (t+r+b,t) C := by
  let Z := (sums a J ×ˢ ({0,a i} : Finset H)) ×ˢ B
  let f := fun x : (H × H) × H => (x.1.1 + x.1.2 + x.2,x.1.1)
  have hJ : J.card + 1 ≤ n+10 := by
    rw [← card_insert_of_notMem hi]
    simpa only [Fintype.card_fin] using card_le_univ (insert i J)
  have hs : ({0,a i} : Finset H).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  have ht : (Z.image f).card ≤ 2^(n+10) * width n := by
    apply card_image_le.trans
    unfold Z
    rw [card_product,card_product]
    apply Nat.mul_le_mul _ hb
    apply (Nat.mul_le_mul (sums_card a J) hs).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hJ
  obtain ⟨C,hc,h⟩ := select hr hn hd (Z.image f) ht
  refine ⟨C,hc,?_⟩
  intro t ht' r hr' b hb'
  apply h
  exact mem_image.mpr ⟨((t,r),b),mem_product.mpr ⟨mem_product.mpr ⟨ht',hr'⟩,hb'⟩,rfl⟩

/-- Deterministic backward selection, then forward substitution. Each subset sum
gets its own denominator, shared by its entire layer of offsets. -/
theorem propagate (hn : 2 ≤ n) (hd : d ≤ n) (hr : Robust n R) (h : Valid (2^n) U A R)
    (a : Fin (n+10) → H) (J : Finset (Fin (n+10))) (B : Finset H) (hb : B.card ≤ width n) :
    ∃ K : Finset H, K.card ≤ budget n J.card ∧
      ∀ {k : ℕ} (P : Fin k → V), Keeps n U P K →
        ∀ s ∈ sums a J, Layer U P R s B (cost n J.card) := by
  induction J using Finset.induction_on generalizing B with
  | empty =>
    refine ⟨B,by simpa [budget] using hb,?_⟩
    intro k P hp s hs
    have hs' : s = 0 := by simpa [sums,CyclicSampling.sample] using hs
    subst s
    exact layer_zero h hp
  | @insert i J hi ih =>
    obtain ⟨C,hc,ht⟩ := choose_parents hn hd hr a J i hi hb
    obtain ⟨K,hk,hi'⟩ := ih C hc
    refine ⟨K ∪ (edges 0 B C ∪ edges (a i) B C),?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact budget_succ hk hb hc
    · intro k P hp s hs
      obtain ⟨t,ht',r,hr',rfl⟩ := sums_decomp a i J hs
      have hp' : Keeps n U P (edges r B C) := by
        apply hp.mono
        intro y hy
        apply mem_union_right
        rcases mem_insert.mp hr' with rfl | hr'
        · exact mem_union_left _ hy
        · rw [mem_singleton.mp hr'] at hy
          exact mem_union_right _ hy
      have hparent := hi' P (hp.mono subset_union_left) t ht'
      rw [card_insert_of_notMem hi,show cost n (J.card+1) = growth n * cost n J.card by
        unfold cost; rw [pow_succ',mul_assoc]]
      exact step h hn hd rfl hb hp' (ht t ht' r hr') hparent

#print axioms propagate

end Cyclic.Network
end
