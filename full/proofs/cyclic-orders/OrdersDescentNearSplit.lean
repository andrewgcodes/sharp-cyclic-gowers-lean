import OrdersNearDefs
import OrdersGowersJoin

/-! Splitting a Boolean polynomial at the first bit. The even part
keeps the degree bound and the odd part has one degree less. -/
noncomputable section
namespace Cyclic.Orders.Near.Bonami
open Finset Completion
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ}

def second (f : Word d → ℝ) : ℝ := 𝔼 w, f w ^ 2
def fourth (f : Word d → ℝ) : ℝ := 𝔼 w, f w ^ 4

lemma second_nn (f : Word d → ℝ) : 0 ≤ second f :=
  expect_nonneg fun _ _ => sq_nonneg _

lemma constant_of_low {f : Word d → ℝ} (hf : low 1 f) (w : Word d) : f w = f ∅ := by
  obtain ⟨c,hc,he⟩ := hf
  have h (u : Word d) : f u = c ∅ := by
    rw [he]
    refine sum_eq_single_of_mem ∅ (by simp) (fun s _ hs => hc s ?_)
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  rw [h w,h ∅]

lemma split {f : Word (d+1) → ℝ} (hf : low (k+1) f) :
    ∃ g h : Word d → ℝ, low (k+1) g ∧ low k h ∧ ∀ w : Word d,
      f (raised w) = g w + h w ∧ f (insert 0 (raised w)) = g w - h w := by
  obtain ⟨c,hc,he⟩ := hf
  let a := fun s : Word d => c (raised s)
  let b := fun s : Word d => c (insert 0 (raised s))
  let g := fun w : Word d => ∑ s ∈ w.powerset, (a s + b s / 2)
  let h := fun w : Word d => ∑ s ∈ w.powerset, -(b s / 2)
  have hb (s : Word d) (hs : k ≤ s.card) : b s = 0 := by
    apply hc
    rw [card_insert_of_notMem (show 0 ∉ raised s from Gowers.zero_notMem_succ _),raised,card_map]
    omega
  refine ⟨g,h,⟨fun s => a s + b s / 2,?_,fun _ => rfl⟩,
    ⟨fun s => -(b s / 2),?_,fun _ => rfl⟩,?_⟩
  · intro s hs
    have ha : a s = 0 := hc _ (by simpa [raised] using hs)
    simp only [ha,hb s (by omega),zero_div,zero_add]
  · intro s hs
    simp [hb s hs]
  intro w
  have hu : f (raised w) = ∑ s ∈ w.powerset, a s := by
    rw [he,raised_powerset,sum_map]
    rfl
  have hv : f (insert 0 (raised w)) =
      (∑ s ∈ w.powerset, a s) + ∑ s ∈ w.powerset, b s := by
    rw [he,sum_powerset_insert (show 0 ∉ raised w from Gowers.zero_notMem_succ _),raised_powerset,sum_map,sum_map]
    rfl
  rw [hu,hv]
  unfold g h
  constructor
  · rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  · rw [← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)

lemma mean_split (u : Word (d+1) → ℝ) :
    (𝔼 w, u w) = 𝔼 w : Word d, (u (raised w) + u (insert 0 (raised w))) / 2 := by
  have hs : (∑ w, u w) = (∑ w : Word d, u (raised w)) +
      ∑ w : Word d, u (insert 0 (raised w)) := by
    have he : (univ : Word (d+1)) = insert 0 (univ.map (Fin.succEmb d)) := by
      rw [Fin.univ_succ,cons_eq_insert]
      rfl
    rw [← powerset_univ, he, sum_powerset_insert (Gowers.zero_notMem_succ _),
      Gowers.succ_powerset,sum_map,sum_map]
    rfl
  rw [Fintype.expect_eq_sum_div_card,hs,Fintype.expect_eq_sum_div_card,← sum_div,
    sum_add_distrib]
  simp only [Word,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,pow_succ]
  ring

variable {f : Word (d+1) → ℝ} {g h : Word d → ℝ}
  (he : ∀ w : Word d, f (raised w) = g w + h w ∧ f (insert 0 (raised w)) = g w - h w)

include he in
lemma second_split : second f = second g + second h := by
  unfold second
  rw [mean_split,← expect_add_distrib]
  refine expect_congr rfl fun w _ => ?_
  rw [(he w).1,(he w).2]
  ring

include he in
lemma fourth_split : fourth f = fourth g + 6 * (𝔼 w, g w ^ 2 * h w ^ 2) + fourth h := by
  unfold fourth
  rw [mean_split,mul_expect,← expect_add_distrib,← expect_add_distrib]
  refine expect_congr rfl fun w _ => ?_
  rw [(he w).1,(he w).2]
  ring

#print axioms split
#print axioms second_split
#print axioms fourth_split
end Cyclic.Orders.Near.Bonami
end
