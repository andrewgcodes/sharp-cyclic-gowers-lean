import OrdersBalanceUpgrade
import SharpPartnersDrop

/-! A finite descent in mean squared error. Every node has a finite
set of successors chosen before the period, and the depth is bounded
independently of the models at the nodes. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset
open Sharp.Balance (energy drop)
variable {s : ℕ}
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

def Instance (A : Entry s) (δ η ρ : ℝ) (D : ℕ) (S : Finset Transfer.Source)
    (R : Finset (Entry s)) (p : ℕ) [NeZero p] (g : Cycle A.model p) :=
  ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
    (Covered s S D ∧ Win S f η) ∨ Improve R f (A.term g) ρ

def Step (A : Entry s) (δ η ρ : ℝ) (D : ℕ) :=
  ∃ (S : Finset Transfer.Source) (R : Finset (Entry s)) (P : ℕ), Covered s S D ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle A.model p,
      Instance A δ η ρ D S R p g

def Finish (A : Entry s) (δ η : ℝ) (D : ℕ) (r : ℝ) :=
  ∃ (S : Finset Transfer.Source) (P : ℕ), Covered s S D ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle A.model p,
      ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
        energy f (A.term g) < r → Win S f η

lemma finite_finish {δ η r : ℝ} {D : ℕ} (H : ∀ A : Entry s, Finish A δ η D r) (T : Finset (Entry s)) :
    ∃ (S : Finset Transfer.Source) (P : ℕ), Covered s S D ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ A ∈ T, ∀ g : Cycle A.model p,
        ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
          energy f (A.term g) < r → Win S f η := by
  choose S P h using H
  refine ⟨T.biUnion S,T.sup P,?_,?_⟩
  · intro x hx
    obtain ⟨A,_,hA⟩ := mem_biUnion.mp hx
    exact (h A).1 _ hA
  intro p _ hp ht A hA g f hf hu he
  exact ((h A).2 p hp ((le_sup (f := P) hA).trans ht) g f hf hu he).mono
    (fun _ hx => mem_biUnion.mpr ⟨A,hA,hx⟩)

theorem iterate {δ η ρ : ℝ} {D : ℕ} (hr : 0 < ρ) (H : ∀ A : Entry s, Step A δ η ρ D) :
    ∃ (S : Finset Transfer.Source) (P : ℕ), Covered s S D ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f → Win S f η := by
  obtain ⟨c,L,hc,hd⟩ := drop hr
  have aux (n : ℕ) : ∀ A : Entry s, Finish A δ η D (n*c) := by
    induction n with
    | zero =>
      intro A
      refine ⟨∅,0,by simp [Covered],?_⟩
      intro p _ hp ht g f hf hu he
      rw [Nat.cast_zero,zero_mul] at he
      exact False.elim ((not_lt_of_ge (expect_nonneg fun _ _ => sq_nonneg _)) he)
    | succ n ih =>
      intro A
      obtain ⟨S,R,P,hs,hH⟩ := H A
      let T := R.biUnion (fun B => L.image (A.upgrade B))
      obtain ⟨S',P',hs',hH'⟩ := finite_finish ih T
      refine ⟨S ∪ S',max P P',?_,?_⟩
      · intro x hx
        exact (mem_union.mp hx).elim (hs x) (hs' x)
      intro p _ hp ht g f hf hu he
      obtain ⟨_,hw⟩|⟨B,hB,u,huB⟩ := hH p hp (le_trans (le_max_left _ _) ht) g f hf hu
      · exact hw.mono subset_union_left
      obtain ⟨a,ha,ha'⟩ := hd p f (A.term g) (B.term u) hf (B.bound u) huB
      have hm : A.upgrade B a ∈ T :=
        mem_biUnion.mpr ⟨B,hB,mem_image_of_mem _ ha⟩
      refine (hH' p hp (le_trans (le_max_right _ _) ht) _ hm (A.update B a g u) f hf hu ?_).mono
        subset_union_right
      rw [Entry.updated]
      rw [Nat.cast_succ] at he
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c)
  obtain ⟨S,P,hs,hH⟩ := aux n (Entry.start s)
  refine ⟨S,P,hs,fun p _ hp ht f hf hu => hH p hp ht (Entry.initial s p) f hf hu ?_⟩
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hc).mp hn)
  apply expect_le univ_nonempty
  intro x _
  change ‖f x - 0‖^2 ≤ 1
  rw [sub_zero]
  exact pow_le_one₀ (norm_nonneg _) (hf _)

#print axioms iterate
end Cyclic.Orders.Nil.Balance
end
