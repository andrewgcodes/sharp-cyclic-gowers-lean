import OrdersShortAgreementPath

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate
open Cube
variable {F : Finset (H → ℝ)} {T : Finset (X →+ H)} {S : Finset H} {U : X → ℝ}

lemma args_card (T : Finset (X →+ H)) (x : X) : (args T x).card ≤ T.card :=
  card_image_le

lemma include_cons (T : Finset (X →+ H)) (S : Finset H) (q : Params k X) (a : X) :
    inputs T S (Fin.cons a q.1,q.2) ⊆ inputs T (S ∪ args T a) q := by
  intro u hu
  rcases mem_union.mp hu with h|h
  · exact mem_union_left _ ((union_subset_union (subset_union_left : S ⊆ S ∪ args T a)
      (Subset.refl _)) h)
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero] at hi
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hi))
  | succ j =>
    simp only [Fin.cons_succ] at hi
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)

lemma shifted (ht : Tower L e F) {a x : X}
    (h : common (fun x => N e L F (S ∪ args T x) (U x)) a x) :
    N e (L+cost e L (e+1)+1) F (S ∪ args T a ∪ args T x) (U x - U (x+a)) := by
  refine ((h.1.enlarge (union_subset_union (subset_union_left : S ⊆ S ∪ args T a)
    (Subset.refl _))).mono (Nat.le_add_right _ _)).sub (ht.compress ?_ h.2)
  intro u hu
  rcases mem_union.mp hu with h|h
  · exact (Span.atom (mem_union_left _ (mem_union_left _ h))).mono Nat.one_le_two_pow
  obtain ⟨φ,hφ,rfl⟩ := mem_image.mp h
  rw [map_add]
  exact (Span.atom (mem_union_right _ (mem_image_of_mem _ hφ))).add
    (.atom (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hφ))))

def shiftCost (e L : ℕ) := L+L+1+(L+cost e L (e+1)+1)

def Good (e L : ℕ) (F : Finset (H → ℝ)) (T : Finset (X →+ H)) (S : Finset H)
    (U : X → ℝ) (a : X) :=
  ∀ y, N e L F (S ∪ args T a ∪ args T y) (U y - U (y+a))

theorem many_shifts {P p a : ℕ} [Fact p.Prime] [Fintype X]
    (hi : Valid e k (shiftCost e L) P m) (hp : P ≤ p)
    (hf : F.card ≤ L) (ht : Tower L e F) (hX : ∀ x : X, p^a • x = 0)
    (hT : T.card ≤ L) (hS : S.card ≤ L)
    (hu : ∀ q : Params (k+1) X, N e L F (inputs T S q) (delta U q.1 q.2))
    (hd : eps L ≤ pr (fun x => N e L F (S ∪ args T x) (U x))) :
    eps (L+L+1) ≤ pr (Good e m F T S U) := by
  have hle : L ≤ shiftCost e L := by unfold shiftCost;omega
  apply (overlap_many hd).trans
  apply pr_mono
  intro b hb
  have hcard : (S ∪ args T b).card ≤ shiftCost e L := (card_union_le _ _).trans
    ((Nat.add_le_add hS ((args_card T b).trans hT)).trans (by unfold shiftCost;omega))
  apply hi hp (hf.trans hle) (ht.mono hle) hX T _ (hT.trans hle) hcard (fun y => U y-U (y+b))
  · intro q
    rw [delta_shift]
    exact ((hu (Fin.cons b q.1,q.2)).mono hle).enlarge (include_cons T S q b)
  · apply (eps_le (Nat.le_add_right _ _)).trans
    exact hb.trans (pr_mono (fun _ hx => (shifted ht hx).mono (Nat.le_add_left _ _)))

def cleanCost (e L m : ℕ) :=
  let n := L+L+1
  L+L+(n+n+1)+pathCost e L n m

theorem compare {P p a B : ℕ} [hp' : Fact p.Prime] [Fintype X]
    (hm : Remove e (cleanCost e L m) P B) (hp : P ≤ p)
    (hD : 2^(depth (L+L+1)) < p) (hf : F.card ≤ L) (ht : Tower L e F)
    (hX : ∀ x : X, p^a • x = 0) (hT : T.card ≤ L) (hS : S.card ≤ L)
    (hg : eps (L+L+1) ≤ pr (Good e m F T S U)) (x : X) :
    N e B F (S ∪ args T x) (U 0 - U x) := by
  have hle : L+L ≤ cleanCost e L m := by unfold cleanCost;dsimp;omega
  have hl : L ≤ cleanCost e L m := (Nat.le_add_right _ _).trans hle
  have hx (z : X × X) : p^a • z = 0 := Prod.ext (hX z.1) (hX z.2)
  refine hm hp (hf.trans hl) (ht.mono hl) hx (double T) _
    ((double_card _).trans ((Nat.add_le_add hT hT).trans hle))
    ((card_union_le _ _).trans ((Nat.add_le_add hS ((args_card T x).trans hT)).trans hle)) _ ?_
  have hh := path_many hp'.out hX hD hg x
  apply (eps_le (by unfold cleanCost;dsimp;omega : L+L+1+(L+L+1)+1 ≤ cleanCost e L m)).trans
  apply hh.trans
  exact pr_mono fun z hz => (at_path ht hz (fun _ h => h)).mono (Nat.le_add_left _ _)

def finalCost (L B : ℕ) := L+B+1

theorem finish {P p a B : ℕ} [Fact p.Prime] [Fintype X]
    (hm : Remove e (finalCost L m) P B) (hp : P ≤ p)
    (hf : F.card ≤ L) (ht : Tower L e F) (hX : ∀ x : X, p^a • x = 0)
    (hT : T.card ≤ L) (hS : S.card ≤ L)
    (hd : eps L ≤ pr (fun x => N e L F (S ∪ args T x) (U x)))
    (hc : ∀ x, N e m F (S ∪ args T x) (U 0 - U x)) (x : X) :
    N e (B+m+1) F (S ∪ args T x) (U x) := by
  have hl : L ≤ finalCost L m := by unfold finalCost;omega
  have h0 : N e B F S (U 0) := by
    refine hm hp (hf.trans hl) (ht.mono hl) hX T S (hT.trans hl) (hS.trans hl) _
      ((eps_le hl).trans (hd.trans (pr_mono ?_)))
    intro y hy
    have he := ((hc y).mono (Nat.le_add_left m L)).add (hy.mono (Nat.le_add_right L m))
    rw [sub_add_cancel] at he
    exact he
  have he := ((h0.enlarge (subset_union_left : S ⊆ S ∪ args T x)).mono
    (Nat.le_add_right B m)).sub ((hc x).mono (Nat.le_add_left m B))
  rw [sub_sub_cancel] at he
  exact he

end Propagate

end Cyclic.Orders.Agreement
end
