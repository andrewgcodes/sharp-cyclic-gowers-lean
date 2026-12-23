import OrdersCoordVariablePerm
import OrdersMomentsPatterns

/-! Freeze only labels which occur on valid configurations. All
three assignments are drawn from the given finite alphabet, so the
threshold depends on its size and the cube dimension alone. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset Cube
open Sharp (eps)
open Moments (grow tail combine frequent rare)
open scoped Classical
set_option autoImplicit false
variable {k L : ℕ} {H : Type} [AddCommGroup H] {η : ℝ}

lemma alt_split (i : Fin k) (g : H → ℝ) (c : Params k H) (b : H) :
    alt (fun w => g (slot w (grow i c b))) =
      alt (fun w => g (slot w c)) + alt (fun w => g (slot w (tail i c b))) := by
  have h := Moments.diff_split univ g i c b
  rw [Moments.Split,if_pos (mem_univ _)] at h
  simpa only [Moments.diff,Moments.signed_full] using h

def bits (k L : ℕ) : ℕ := L + (L*2^k + (L*2^k + L*2^k))

lemma bits_le (k L : ℕ) : L ≤ bits k L := Nat.le_add_right _ _

omit [AddCommGroup H] in
lemma label_size {S : Finset (H → ℝ)} (hs : S.card ≤ 2^L) (k : ℕ) :
    Fintype.card (Word k → ↥S) ≤ 2^(L*2^k) := by
  rw [Fintype.card_fun,Fintype.card_coe,pow_mul]
  simpa only [Word,Fintype.card_finset,Fintype.card_fin] using Nat.pow_le_pow_left hs (2^k)

variable {P : Type} [Fintype P] [Nonempty P]

lemma min_mass (hp : Fintype.card P ≤ 2^(L*2^k)) (he : eps L ≤ η) :
    eps (bits k L) ≤ η / Counting.size (P × P × P) := by
  have hc : Fintype.card (P × P × P) ≤ 2^(L*2^k + (L*2^k + L*2^k)) := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
    exact Nat.mul_le_mul hp (Nat.mul_le_mul hp hp)
  apply le_trans _ (div_le_div_of_nonneg_right he (Counting.size_pos _).le)
  rw [eps,bits,pow_add,eps,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by positivity) (Counting.size_pos _)
  rw [Counting.size]
  exact_mod_cast hc

variable [Fintype H] {F : Params k H → Word k → H → ℝ} {g : H → ℝ}

def success (g : H → ℝ) (F : Params k H → Word k → H → ℝ) (c : Params k H) : Prop :=
  alt (fun w => g (slot w c)) = eval (F c) c

omit [Fintype H] in
lemma valid_split (i : Fin k) (z : Params k H × H) (h : Moments.valid (success g F) i z) :
    eval (F (grow i z.1 z.2)) (grow i z.1 z.2) = eval (F z.1) z.1 +
      eval (F (tail i z.1 z.2)) (tail i z.1 z.2) := by
  rw [← h.1,← h.2.1,← h.2.2]
  exact alt_split _ _ _ _

lemma freeze_split (hp : Fintype.card P ≤ 2^(L*2^k)) (he : eps L ≤ η)
    (hv : pr (fun c => ¬success g F c) ≤ η) (label : Params k H → P)
    (hlabel : ∀ x y, label x = label y → F x = F y)
    (i : Fin k) :
    pr (fun z : Params k H × H => ¬eps (bits k L) ≤ pr (fun y : Params k H × H =>
      eval (F (grow i z.1 z.2)) (grow i y.1 y.2) = eval (F z.1) y.1 +
        eval (F (tail i z.1 z.2)) (tail i y.1 y.2))) ≤ 4*η := by
  have hη := (eps_pos L).le.trans he
  refine (pr_mono ?_).trans (Moments.retain_prob label hη hv i)
  intro z hz h
  refine hz ((min_mass hp he).trans (h.2.trans (pr_mono ?_)))
  intro y hy
  have ha := hlabel _ _ (congrArg Prod.fst hy.2)
  have hb := hlabel _ _ (congrArg (fun x => x.2.1) hy.2)
  have hc := hlabel _ _ (congrArg (fun x => x.2.2) hy.2)
  exact (show eval (F (grow i z.1 z.2)) (grow i y.1 y.2) = eval (F z.1) y.1 +
      eval (F (tail i z.1 z.2)) (tail i y.1 y.2) by
    rw [← ha,← hb,← hc]
    exact valid_split i y hy.1)

lemma freeze_perm (hp : Fintype.card P ≤ 2^(L*2^k)) (he : eps L ≤ η)
    (hv : pr (fun c => ¬success g F c) ≤ η) (label : Params k H → P)
    (hlabel : ∀ x y, label x = label y → F x = F y)
    (σ : Equiv.Perm (Fin k)) :
    pr (fun c => ¬eps (bits k L) ≤ pr (fun y =>
      eval (F (axes H σ c)) (axes H σ y) = eval (F c) y)) ≤ 4*η := by
  let V := fun c => success g F (axes H σ c) ∧ success g F c
  let T := fun c => (label (axes H σ c),label c,label c)
  have hη := (eps_pos L).le.trans he
  have hbad : pr (fun c => ¬V c) ≤ η+η := by
    have ha := (Moments.pr_iso (axes H σ) (fun c => ¬success g F c)).le.trans hv
    exact combine ha hv fun _ h h' hn => hn ⟨not_not.mp h,not_not.mp h'⟩
  refine le_trans ?_ (show η+η+η ≤ 4*η by linarith)
  refine combine hbad (rare V T η hη) ?_
  intro c hc h hc'
  have ht : frequent V T η c := by_contra fun hh => h ⟨not_not.mp hc,hh⟩
  refine hc' ((min_mass hp he).trans (ht.2.trans (pr_mono ?_)))
  intro y hy
  have ha : F (axes H σ y) = F (axes H σ c) := hlabel _ _ (congrArg Prod.fst hy.2)
  have hb : F y = F c := hlabel _ _ (congrArg (fun x => x.2.1) hy.2)
  rw [← ha,← hb,← hy.1.1,← hy.1.2]
  exact alt_axes _ _ _

#print axioms freeze_split
#print axioms freeze_perm
end Cyclic.Orders.Agreement.Variable
