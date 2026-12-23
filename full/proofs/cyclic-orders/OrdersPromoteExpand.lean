import OrdersPromoteMetricMode

/-! Expansion with errors. At full arity the number of split tests
is exactly one less than the number of vertices. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Repair
open Cube Finset Moments
open scoped Classical
set_option autoImplicit false
variable {k D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V] {η : ℝ}
  (B : Balls V) {r : Params k H → V}

def volumeN (k : ℕ) := 2^k

lemma volumeN_pos (k : ℕ) : 1 ≤ volumeN k := Nat.one_le_two_pow

lemma volumeN_cast (k : ℕ) : (volumeN k:ℝ) = volume k := by simp [volumeN,volume]

def splits (k D : ℕ) := (volumeN k - 1)*D

lemma splits_succ (k D : ℕ) : splits (k+1) D = splits k D + splits k D + D := by
  have h := volumeN_pos k
  have he : volumeN (k+1) = volumeN k * 2 := pow_succ _ _
  rw [splits,he,show volumeN k*2-1 = (volumeN k-1)+(volumeN k-1)+1 by omega,
    add_mul,add_mul,one_mul,splits]

def AllSplit (D : ℕ) (r : Params k H → V) : Prop :=
  ∀ i c b, B.near D (defect r i c b)

lemma expand_step {i : Fin k} {d : Word k} (hi : i ∉ d) (c : Params k H) (t : Steps k H)
    (hx : B.near (splits d.card D) (expand univ d r (grow i c (t i)) t - r (grow i c (t i))))
    (hy : B.near (splits d.card D)
      (expand univ d r (tail i c (t i)) (Function.update t i (c.1 i)) - r (tail i c (t i))))
    (hz : B.near D (defect r i c (t i))) :
    B.near (splits (insert i d).card D) (expand univ (insert i d) r c t - r c) := by
  rw [card_insert_of_notMem hi,splits_succ,expand_insert _ hi,if_pos (mem_univ _)]
  convert B.triangle (B.minus hx hy) hz using 1
  unfold defect
  abel

lemma expand_all (hr : AllSplit B D r) (d : Word k) (c : Params k H) (t : Steps k H) :
    B.near (splits d.card D) (expand univ d r c t - r c) := by
  induction d using Finset.induction_on generalizing c t with
  | empty =>
    simp [expand,predict,signed,move,slot_eq,B.zero,
      show ∀ t : Steps k H, Moments.mask ∅ t = 0 by intro t; ext; simp [Moments.mask]]
  | @insert i d hi ih =>
    exact expand_step B hi c t (ih _ _) (ih _ _) (hr _ _ _)

lemma predict_all (hr : AllSplit B D r) (c : Params k H) (t : Steps k H) :
    B.near (splits k D) (predict univ r c t - r c) := by
  simpa only [expand,inter_univ,card_univ,Fintype.card_fin,show ∀ u : Steps k H,
    Moments.mask univ u = u by intro u;ext;simp [Moments.mask],add_sub_cancel] using
    expand_all B hr univ c (t-c.1)

variable [Fintype H]

def MostlySplit (D : ℕ) (r : Params k H → V) (η : ℝ) : Prop :=
  ∀ i, pr (fun z : Params k H × H => ¬B.near D (defect r i z.1 z.2)) ≤ η

lemma expand_near (hr : MostlySplit B D r η) (d : Word k) :
    pr (fun z : Params k H × Steps k H =>
      ¬B.near (splits d.card D) (expand univ d r z.1 z.2 - r z.1)) ≤ (2^d.card-1)*η := by
  induction d using Finset.induction_on with
  | empty =>
    simp [Gowers.pr_expect,expand,predict,signed,move,slot_eq,B.zero,
      show ∀ t : Steps k H, Moments.mask ∅ t = 0 by intro t;ext;simp [Moments.mask]]
  | @insert i d hi ih =>
    let P := fun z : Params k H × Steps k H =>
      ¬B.near (splits d.card D) (expand univ d r z.1 z.2 - r z.1)
    let T := fun z : Params k H × H => ¬B.near D (defect r i z.1 z.2)
    have h₁ := (pr_grow_t i P).le.trans ih
    have h₂ := (pr_tail_t i P).le.trans ih
    have h₃ := (pr_at i T).le.trans (hr i)
    have h := (union_bound _ _).trans (add_le_add h₁ h₂)
    conv_rhs => rw [card_insert_of_notMem hi,pow_succ,
      show ((2:ℝ)^d.card*2-1)*η = ((2^d.card-1)*η + (2^d.card-1)*η) + η by ring]
    refine combine h h₃ ?_
    rintro ⟨c,t⟩ hx ht
    obtain ⟨hu,hv⟩ := not_or.mp hx
    exact not_not.mpr (expand_step B hi c t (not_not.mp hu) (not_not.mp hv) (not_not.mp ht))

theorem predict_near (hη : 0 ≤ η) (hr : MostlySplit B D r η) :
    pr (fun z : Params k H × Steps k H =>
      ¬B.near (splits k D) (predict univ r z.1 z.2 - r z.1)) ≤ volume k * η := by
  let P := fun z : Params k H × Steps k H =>
    ¬B.near (splits k D) (predict univ r z.1 z.2 - r z.1)
  have he : pr (fun z : Params k H × Steps k H => P (z.1,z.1.1+z.2)) = pr P := by
    apply pr_hom (fun z : Params k H × Steps k H => (z.1,z.1.1+z.2))
    · exact fun a b => Prod.ext rfl (by simp only [Prod.fst_add,Prod.snd_add]; abel)
    · exact fun z => ⟨(z.1,z.2-z.1.1),by simp⟩
  have hu := expand_near B hr univ
  simp only [expand,inter_univ,card_univ,Fintype.card_fin,
    show ∀ t : Steps k H, Moments.mask univ t = t by intro t; ext; simp [Moments.mask]] at hu
  exact he.ge.trans (hu.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hη))

#print axioms predict_all
#print axioms predict_near
end Cyclic.Orders.Agreement.Repair
end
