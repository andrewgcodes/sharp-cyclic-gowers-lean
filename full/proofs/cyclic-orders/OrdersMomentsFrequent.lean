import OrdersMomentsFreeze

/-! Every actual weak row is a mixed symbol of a fixed expression
which vanishes on a reciprocal-moderate fraction of input tuples. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row grow tail)
open Sharp (eps)
variable {e k d L : ℕ} {H I : Type} [AddCommGroup H] [Fintype H] [Fintype I]

def Frequent (e k L : ℕ) (J : Type) [Fintype J] (F : Fin d → H → ℝ) (w : Row d) :=
  ∃ (p : J → Vars k → ℤ) (u : J → Row d) (t : Fin e → Vars k),
    Bounded p u ((k+2)*e) L ∧ series p u t = w ∧
      eps (massBits L) ≤ pr (fun x => expression p u F x = 0)

instance pattern_nonempty (L : ℕ) : Nonempty ↥(boxSet L) :=
  ⟨⟨0, mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩⟩⟩

lemma frequent_rows {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {F : Fin d → H → ℝ} {V : Params k H → Prop} {g : H → ℝ}
    (hd : d ≤ L) (hi : Fintype.card I ≤ L) (ha : ∀ c, Bounded p (a c) e L)
    (he : ∀ c, V c → alt (fun t => g (slot t c)) = expression p (a c) F (tuple c))
    {η : ℝ} (hη : eps L ≤ η) (w : Row d)
    (hw : w ∈ Weak e p a (Moments.retain V (label ha) η)) : Frequent e k L (Three I) F w := by
  obtain ⟨i,c,b,hg,t,rfl⟩ := hw
  have hp := ha (grow i c b)
  have hl := ha c
  have hr := ha (tail i c b)
  refine ⟨_,_,t,triple_bound i hp hl hr,rfl,?_⟩
  rw [← Moments.pr_iso (splitEquiv k H)]
  have hmass : eps (massBits L) ≤ η /
      Counting.size (Pattern I d L × Pattern I d L × Pattern I d L) := by
    apply le_trans _ (div_le_div_of_nonneg_right hη (Counting.size_pos _).le)
    rw [massBits,eps,pow_add,eps,div_div]
    exact div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (by positivity) (Counting.size_pos _))
      (mul_le_mul_of_nonneg_left (pattern_size hd hi) (by positivity))
  refine hmass.trans (hg.2.trans (pr_mono ?_))
  rintro ⟨y,r⟩ ⟨hy,hs⟩
  obtain ⟨h₁,h₂,h₃⟩ := hy
  have h4 : a (grow i y r) = a (grow i c b) := same_label (ha := ha) (congrArg Prod.fst hs)
  have h5 : a y = a c := same_label (ha := ha) (congrArg (fun z => z.2.1) hs)
  have h6 : a (tail i y r) = a (tail i c b) := same_label (ha := ha) (congrArg (fun z => z.2.2) hs)
  rw [← h4,← h5,← h6]
  exact triple_zero i p _ _ _ F y r (he _ h₁) (he _ h₂) (he _ h₃)

end Reduce
#print axioms Reduce.frequent_rows
end Cyclic.Orders.Agreement
end
