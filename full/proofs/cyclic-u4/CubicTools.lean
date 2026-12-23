/-
Subgroup covering, shared observations and metric compression.

The main statements are in the Cyclic namespace. Search for the final
#print commands to see the exact names. All logarithms are natural.
Law is a probability mass function on a finite type. For independent draws,
P.rd Q is H(P − Q) − (H(P) + H(Q))/2 and P.cost Q is H(P + Q) − H(P).
Law.haar U is the uniform law on the subgroup U, and p.coverage U W is
the probability that U(i) is contained in W when i has law p.

The constants are explicit for verification and have not been optimized.
The theorem rational_intersection covers Section 4. It holds
for any rational vector space. Records.rangeSize counts the number of
different joint evaluations of all linear forms belonging to the space.
Records.shared_additive also treats arbitrary label partitions when the
shared rational observations respect all pair-sum equalities.
The last three results concern Proposition 5.1 and Corollary 5.2.
Counting.size and Counting.num return real cardinalities. To specialize to
a translation-invariant pseudometric with radius r, put B.near t x iff
the distance of x from zero is at most t*r, including the case r = 0.
The data are extended arbitrarily outside A. The spans in the conclusions
are differences of two subset sums. The numeric factor in front of Q can
be absorbed by increasing Q. An alternative proof of the same binary
estimate keeps W + V rather than W - V and averages out V at the end.
The mixed-sum hypothesis allows restriction of the domain by E.

This is not a formal proof of the full inverse theorem.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! ## 1. Finite probability distributions and conditioning -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
set_option autoImplicit false

@[ext] structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nn : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law

variable {α β γ ω : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ω]

def avg (p : Law α) (f : α → ℝ) : ℝ := ∑ x, p.mass x * f x

variable (p : Law α) (q : Law β)

@[simp] theorem avg_const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_add (f g : α → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_smul (a : ℝ) (f : α → ℝ) :
    p.avg (fun x => a * f x) = a * p.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

theorem avg_mul (a : ℝ) (f : α → ℝ) :
    p.avg (fun x => f x * a) = p.avg f * a := by
  simp only [avg, sum_mul, mul_assoc]

theorem avg_swap (f : α → β → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem avg_sum (f : α → β → ℝ) :
    p.avg (fun x => ∑ y, f x y) = ∑ y, p.avg (fun x => f x y) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_mono {f g : α → ℝ} (h : ∀ x, 0 < p.mass x → f x ≤ g x) :
    p.avg f ≤ p.avg g := by
  apply sum_le_sum
  intro x _
  rcases (p.nn x).eq_or_lt with he|hx
  · simp only [← he, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h x hx) (p.nn x)

theorem avg_congr {f g : α → ℝ} (h : ∀ x, 0 < p.mass x → f x = g x) :
    p.avg f = p.avg g := by
  exact le_antisymm (p.avg_mono (fun x hx => (h x hx).le))
    (p.avg_mono (fun x hx => (h x hx).ge))

theorem avg_of_le {f : α → ℝ} {a : ℝ} (h : ∀ x, 0 < p.mass x → f x ≤ a) :
    p.avg f ≤ a := by
  simpa only [avg_const] using (p.avg_mono (g := fun _ => a) h)

theorem le_avg {f : α → ℝ} {a : ℝ} (h : ∀ x, 0 < p.mass x → a ≤ f x) :
    a ≤ p.avg f := by
  simpa only [avg_const] using (p.avg_mono (f := fun _ => a) h)

def pure (x : α) : Law α where
  mass := fun y => if x = y then 1 else 0
  nn := fun _ => by split <;> simp
  total := by simp

@[simp] theorem avg_pure (x : α) (f : α → ℝ) : (pure x).avg f = f x := by
  simp [avg,pure]

def bind (f : α → Law β) : Law β where
  mass y := p.avg fun x => (f x).mass y
  nn y := p.le_avg fun i _ => (f i).nn y
  total := by
    rw [← avg_sum p (fun i j => (f i).mass j)]
    simp [Law.total]

@[simp] theorem avg_bind (f : α → Law β) (g : β → ℝ) :
    (p.bind f).avg g = p.avg (fun x => (f x).avg g) := by
  change (∑ y, (p.avg fun x => (f x).mass y) * g y) = _
  simp only [← avg_mul]
  rw [← avg_sum p (fun x y => (f x).mass y * g y)]
  rfl

def map (f : α → β) : Law β := p.bind (fun x => pure (f x))

@[simp] theorem avg_map (f : α → β) (g : β → ℝ) :
    (p.map f).avg g = p.avg (fun x => g (f x)) := by
  simp [map]

theorem mass_map (f : α → β) (y : β) :
    (p.map f).mass y = ∑ x, if f x = y then p.mass x else 0 := by
  change (∑ x, p.mass x * (if f x = y then 1 else 0)) = _
  simp

theorem avg_ext {p q : Law α} (he : ∀ f, p.avg f = q.avg f) : p = q := by
  ext x
  simpa [avg] using he (fun y => if y = x then 1 else 0)

@[simp] theorem map_id : p.map (fun a => a) = p := avg_ext (fun f => by simp)

@[simp] theorem map_map (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (fun i => g (f i)) := by
  apply avg_ext
  intro h
  simp

theorem mass_le_map (f : α → β) (x : α) :
    p.mass x ≤ (p.map f).mass (f x) := by
  rw [mass_map]
  have h := single_le_sum (s := (univ : Finset α))
    (f := fun z => if f z = f x then p.mass z else 0)
    (fun i _ => by split; exact p.nn i; exact le_rfl) (mem_univ x)
  simpa only [if_pos] using h

theorem mass_map_pos (f : α → β) {x : α} (hx : 0 < p.mass x) :
    0 < (p.map f).mass (f x) := hx.trans_le (p.mass_le_map f x)

def prod : Law (α × β) := p.bind (fun i => q.map (fun j => (i,j)))

@[simp] theorem avg_prod (f : α × β → ℝ) :
    (p.prod q).avg f = p.avg (fun x => q.avg (fun y => f (x,y))) := by
  simp [prod]

theorem prod_mass (x : α) (y : β) : (p.prod q).mass (x,y) = p.mass x * q.mass y := by
  change p.avg (fun i => (q.map (fun j => (i,j))).mass (x,y)) = _
  simp [avg,mass_map,Prod.mk.injEq,ite_and]

theorem avg_ite (f : α → β) (b : β) :
    p.avg (fun a => if f a = b then 1 else 0) = (p.map f).mass b := by
  simp only [avg, mass_map, mul_ite, mul_one, mul_zero]

def post (f : α → β) (y : β) : Law α :=
  if h : 0 < (p.map f).mass y then
    { mass := fun i => (if f i = y then p.mass i else 0) / (p.map f).mass y
      nn := by
        intro i
        apply div_nonneg _ h.le
        split
        · exact p.nn i
        · exact le_rfl
      total := by
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [← div_eq_mul_inv, ← mass_map]
        exact div_self h.ne' }
  else p

theorem post_mass (f : α → β) (y : β) (hy : 0 < (p.map f).mass y) (x : α) :
    (p.post f y).mass x = (if f x = y then p.mass x else 0) / (p.map f).mass y := by
  rw [post,dif_pos hy]

theorem post_support (f : α → β) {x : α} {y : β} (hy : 0 < (p.map f).mass y)
    (hx : 0 < (p.post f y).mass x) : f x = y ∧ 0 < p.mass x := by
  rw [post_mass p f _ hy] at hx
  by_cases he : f x = y
  · rw [if_pos he] at hx
    refine ⟨he,?_⟩
    rcases (p.nn x).eq_or_lt with h|h
    · simp [← h] at hx
    · exact h
  · simp [he] at hx

theorem post_mul (f : α → β) (y : β) (x : α) :
    (p.map f).mass y * (p.post f y).mass x = if f x = y then p.mass x else 0 := by
  rcases (p.map f).nn y |>.eq_or_lt with hy|hy
  · rw [← hy,zero_mul]
    by_cases he : f x = y
    · rw [if_pos he]
      exact le_antisymm (p.nn x) ((p.mass_le_map f x).trans_eq (by rw [he,← hy]))
    · rw [if_neg he]
  · rw [post_mass p f _ hy, mul_div_cancel₀ _ hy.ne']

theorem avg_post (f : α → β) (g : β → α → ℝ) :
    (p.map f).avg (fun y => (p.post f y).avg (g y)) = p.avg (fun x => g (f x) x) := by
  unfold avg
  simp only [mul_sum, ← mul_assoc, post_mul]
  rw [sum_comm]
  simp

@[simp] theorem bind_post (f : α → β) : (p.map f).bind (p.post f) = p := by
  apply avg_ext
  intro g
  rw [avg_bind, avg_post p f (fun _ => g)]

end Law
end Cyclic

end

/-! ## 2. Entropy, relative entropy, and the chain rule -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
set_option autoImplicit false
variable {α β γ ω τ : Type}

def pair (X : ω → α) (Y : ω → β) (i : ω) : α × β := (X i, Y i)
infixr:52 " ⊗ᵥ " => pair

def determines (X : ω → α) (Y : ω → β) :=
  ∀ i j, X i = X j → Y i = Y j

theorem pair_eq_iff (X : ω → α) (Y : ω → β) (i j : ω) :
    (X ⊗ᵥ Y) i = (X ⊗ᵥ Y) j ↔ X i = X j ∧ Y i = Y j := Prod.mk.injEq _ _ _ _ |>.to_iff

namespace Law
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype ω] [Fintype τ]

def H (p : Law α) : ℝ := p.avg fun x => -Real.log (p.mass x)
def ent (p : Law ω) (X : ω → α) : ℝ := (p.map X).H
def cond (p : Law ω) (X : ω → α) (Y : ω → β) := p.ent (X ⊗ᵥ Y) - p.ent Y
def MI (p : Law ω) (X : ω → α) (Y : ω → β) := p.ent X + p.ent Y - p.ent (X ⊗ᵥ Y)
def CMI (p : Law ω) (X : ω → α) (Y : ω → β) (U : ω → γ) :=
  p.cond X U + p.cond Y U - p.cond (X ⊗ᵥ Y) U
def KL (p q : Law α) := p.avg (fun x => -Real.log (q.mass x)) - p.H

variable (p : Law ω)

theorem ent_expand (X : ω → α) : p.ent X = p.avg (fun i => -Real.log ((p.map X).mass (X i))) := by
  rw [ent,H,avg_map]

@[simp] theorem ent_id : p.ent (fun i => i) = p.H := by rw [ent,map_id]

theorem le_one (x : ω) : p.mass x ≤ 1 :=
  (single_le_sum (s := (univ : Finset ω)) (f := p.mass) (fun i _ => p.nn i) (mem_univ x)).trans_eq p.total

theorem H_nonneg : 0 ≤ p.H :=
  p.le_avg fun x hx => neg_nonneg.mpr (Real.log_nonpos hx.le (p.le_one x))

theorem ent_nonneg (X : ω → α) : 0 ≤ p.ent X := (p.map X).H_nonneg

theorem ent_le {X : ω → α} {Y : ω → β} (h : determines X Y) :
    p.ent Y ≤ p.ent X := by
  rw [ent_expand,ent_expand]
  apply avg_mono
  intro i hi
  apply neg_le_neg
  apply Real.log_le_log (p.mass_map_pos X hi)
  simp only [mass_map]
  apply sum_le_sum
  intro j _
  by_cases e : X j = X i
  · rw [if_pos e,if_pos (h j i e)]
  · rw [if_neg e]
    split
    · exact p.nn j
    · exact le_rfl

theorem ent_eq {X : ω → α} {Y : ω → β} (h : ∀ i j, X i = X j ↔ Y i = Y j) :
    p.ent X = p.ent Y :=
  le_antisymm (p.ent_le fun i j => (h i j).mpr) (p.ent_le fun i j => (h i j).mp)

theorem ent_swap (X : ω → α) (Y : ω → β) :
    p.ent (X ⊗ᵥ Y) = p.ent (Y ⊗ᵥ X) := by
  apply ent_eq
  simp [pair, and_comm]

theorem ent_assoc (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    p.ent ((X ⊗ᵥ Y) ⊗ᵥ Z) = p.ent (X ⊗ᵥ Y ⊗ᵥ Z) := by
  apply ent_eq
  simp [pair, and_assoc]

theorem cond_nonneg (X : ω → α) (Y : ω → β) : 0 ≤ p.cond X Y := by
  apply sub_nonneg.mpr
  apply ent_le
  intro i j h
  exact congrArg Prod.snd h

theorem KL_nonneg (q : Law ω) (ha : ∀ x, 0 < p.mass x → 0 < q.mass x) :
    0 ≤ p.KL q := by
  unfold KL H avg
  rw [← sum_sub_distrib]
  suffices h : (∑ x, (p.mass x - q.mass x)) ≤
      ∑ x, (p.mass x * -Real.log (q.mass x) - p.mass x * -Real.log (p.mass x)) by
    rw [sum_sub_distrib, p.total, q.total, sub_self] at h
    exact h
  apply sum_le_sum
  intro x _
  rcases (p.nn x).eq_or_lt with hz|hp
  · simpa only [← hz,zero_mul,sub_self,zero_sub,neg_nonpos] using q.nn x
  · have hq := ha x hp
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [Real.log_div hq.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at h
    linarith

theorem H_le_cross (q : Law ω) (ha : ∀ x, 0 < p.mass x → 0 < q.mass x) :
    p.H ≤ p.avg (fun x => -Real.log (q.mass x)) :=
  sub_nonneg.mp (p.KL_nonneg q ha)

theorem post_marg (X : ω → α) (Y : ω → β) (a : α) (b : β) :
    (p.map Y).mass b * ((p.post Y b).map X).mass a =
      (p.map (X ⊗ᵥ Y)).mass (a,b) := by
  rw [mass_map (p.post Y b) X, mul_sum, mass_map p (X ⊗ᵥ Y)]
  apply sum_congr rfl
  intro i _
  by_cases he : X i = a
  · simp only [he, if_true, post_mul, pair, Prod.mk.injEq, true_and]
  · simp only [he, if_false, mul_zero, pair, Prod.mk.injEq, false_and]

theorem post_map_pos (X : ω → α) (Y : ω → β) (b : β) (hb : 0 < (p.map Y).mass b)
    {a : α} (ha : 0 < ((p.post Y b).map X).mass a) :
    0 < (p.map X).mass a := by
  have pos := mul_pos hb ha
  rw [post_marg] at pos
  refine pos.trans_le ?_
  rw [mass_map, mass_map]
  apply sum_le_sum
  intro i _
  by_cases he : X i = a
  · simp only [he, pair, Prod.mk.injEq, true_and, if_true]
    split
    · exact le_rfl
    · exact p.nn i
  · simp only [he, pair, Prod.mk.injEq, false_and, if_false, le_refl]

theorem chain (X : ω → α) (Y : ω → β) :
    p.cond X Y = (p.map Y).avg (fun y => (p.post Y y).ent X) := by
  simp only [cond,ent_expand,← avg_sub]
  rw [avg_post p Y (fun y i => -Real.log (((p.post Y y).map X).mass (X i)))]
  apply avg_congr
  intro i hi
  have hy := p.mass_map_pos Y hi
  have hxy := p.mass_map_pos (X ⊗ᵥ Y) hi
  have hpos : 0 < ((p.post Y (Y i)).map X).mass (X i) := by
    by_contra! h
    have bad := mul_nonpos_of_nonneg_of_nonpos hy.le h
    rw [post_marg] at bad
    exact not_lt.mpr bad hxy
  simp only [pair]
  rw [← post_marg]
  rw [Real.log_mul hy.ne' hpos.ne']
  ring

theorem cond_le (X : ω → α) (Y : ω → β) :
    p.cond X Y ≤ p.ent X := by
  rw [chain]
  let g := fun (_ : β) (i : ω) => -Real.log ((p.map X).mass (X i))
  have h : (p.map Y).avg (fun y => (p.post Y y).ent X)
       ≤ (p.map Y).avg (fun y => (p.post Y y).avg (g y)) := by
    apply avg_mono
    intro y hy
    have t := ((p.post Y y).map X).H_le_cross (p.map X) (fun _ h => p.post_map_pos X Y y hy h)
    rw [avg_map] at t
    exact t
  rw [avg_post p Y g] at h
  rw [ent_expand]
  exact h

theorem subadd (X : ω → α) (Y : ω → β) :
    p.ent (X ⊗ᵥ Y) ≤ p.ent X + p.ent Y :=
  sub_le_iff_le_add.mp (p.cond_le X Y)

theorem MI_nonneg (X : ω → α) (Y : ω → β) : 0 ≤ p.MI X Y := sub_nonneg.mpr (p.subadd X Y)

theorem cond_subadd (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    p.cond (X ⊗ᵥ Y) Z ≤ p.cond X Z + p.cond Y Z := by
  simp only [chain, ← avg_add]
  exact (p.map Z).avg_mono fun z _ => (p.post Z z).subadd X Y

theorem CMI_nonneg (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    0 ≤ p.CMI X Y Z := sub_nonneg.mpr (p.cond_subadd X Y Z)

theorem cond_pair_chain (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    p.cond (X ⊗ᵥ Y) Z = p.cond X (Y ⊗ᵥ Z) + p.cond Y Z := by
  unfold cond
  rw [ent_assoc]
  ring

theorem cond_more (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    p.cond X (Y ⊗ᵥ Z) ≤ p.cond X Z := by
  have h := p.cond_subadd X Y Z
  rw [cond_pair_chain] at h
  exact le_of_add_le_add_right h

end Law
end Cyclic

end

/-! ## 3. Information identities for two experiments with a common transcript -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Law
set_option autoImplicit false

variable {α α' β β' γ γ' σ τ ω : Type}
  [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ']
  [Fintype σ] [Fintype τ] [Fintype ω]
variable (p : Law ω)

theorem cond_ext {X : ω → α} {Y : ω → β} {T : ω → γ} {U : ω → σ}
    (he : ∀ i j, X i = X j ↔ Y i = Y j) (hu : ∀ i j, T i = T j ↔ U i = U j) :
    p.cond X T = p.cond Y U := by
  unfold cond
  rw [p.ent_eq hu, p.ent_eq (X := X ⊗ᵥ T) (Y := Y ⊗ᵥ U) (by simp [pair,he,hu])]

theorem cond_le_cond {T : ω → β} {U : ω → γ} (X : ω → α)
    (h : determines U T) : p.cond X U ≤ p.cond X T := by
  have hh := p.cond_more X U T
  have e : p.cond X (U ⊗ᵥ T) = p.cond X U := by
    apply p.cond_ext (fun _ _ => Iff.rfl)
    intro i j
    rw [pair_eq_iff]
    exact ⟨And.left,fun q => ⟨q,h i j q⟩⟩
  rwa [e] at hh

theorem CMI_swap (X : ω → α) (Y : ω → β) (T : ω → γ) :
    p.CMI X Y T = p.CMI Y X T := by
  unfold CMI
  rw [add_comm, p.cond_ext (X := X ⊗ᵥ Y) (Y := Y ⊗ᵥ X)
      (by simp [pair,and_comm]) (fun _ _ => Iff.rfl)]

theorem CMI_as_drop (X : ω → α) (Y : ω → β) (T : ω → γ) :
    p.CMI X Y T = p.cond X T - p.cond X (Y ⊗ᵥ T) := by
  unfold CMI
  rw [cond_pair_chain]
  ring

theorem CMI_chain (X : ω → α) (Y : ω → β) (Z : ω → γ) (T : ω → τ) :
    p.CMI X (Y ⊗ᵥ Z) T = p.CMI X Z T + p.CMI X Y (Z ⊗ᵥ T) := by
  simp only [CMI_as_drop]
  have e : p.cond X ((Y ⊗ᵥ Z) ⊗ᵥ T) = p.cond X (Y ⊗ᵥ Z ⊗ᵥ T) := by
    apply p.cond_ext (fun _ _ => Iff.rfl)
    simp [pair,and_assoc]
  rw [e]
  ring

theorem CMI_first (X : ω → α) (Y : ω → β) (Z : ω → γ) (T : ω → τ) :
    p.CMI X Z T ≤ p.CMI X (Y ⊗ᵥ Z) T := by
  rw [CMI_chain]
  exact le_add_of_nonneg_right (CMI_nonneg _ _ _ _)

theorem CMI_second (X : ω → α) (Y : ω → β) (Z : ω → γ) (T : ω → τ) :
    p.CMI X Y T ≤ p.CMI X (Y ⊗ᵥ Z) T := by
  rw [CMI_as_drop,CMI_as_drop]
  apply sub_le_sub_left
  apply cond_le_cond
  intro i j h
  simp only [pair,Prod.mk.injEq] at *
  exact ⟨h.1.1,h.2⟩

theorem chain_dpi (S : ω → α) (V : ω → β) (L : ω → γ) (R : ω → σ) (T : ω → τ)
    (hl : p.CMI L R (S ⊗ᵥ T) = 0)
    (hr : p.CMI S R (V ⊗ᵥ T) = 0) :
    p.CMI L R T ≤ p.CMI S V T := by
  calc
    _ = p.CMI R L T := p.CMI_swap _ _ _
    _ ≤ p.CMI R (L ⊗ᵥ S) T := p.CMI_second _ _ _ _
    _ = p.CMI S R T := by rw [CMI_chain,CMI_swap p R L,hl,add_zero,CMI_swap]
    _ ≤ p.CMI S (R ⊗ᵥ V) T := p.CMI_second _ _ _ _
    _ = p.CMI S V T := by rw [CMI_chain,hr,add_zero]

theorem cross_info_identity (A : ω → α) (B : ω → β) (U : ω → γ)
    (Ap : ω → α') (Bp : ω → β') (Up : ω → γ') (T : ω → τ) :
    p.cond ((A ⊗ᵥ Ap) ⊗ᵥ B ⊗ᵥ Bp) ((U ⊗ᵥ Up) ⊗ᵥ T) =
    p.cond (A ⊗ᵥ B) (U ⊗ᵥ T) + p.cond (Ap ⊗ᵥ Bp) (Up ⊗ᵥ T) -
      p.CMI ((A ⊗ᵥ B) ⊗ᵥ U) ((Ap ⊗ᵥ Bp) ⊗ᵥ Up) T + p.CMI U Up T := by
  have h : p.cond ((A ⊗ᵥ Ap) ⊗ᵥ B ⊗ᵥ Bp) ((U ⊗ᵥ Up) ⊗ᵥ T) =
      p.cond (((A ⊗ᵥ B) ⊗ᵥ U) ⊗ᵥ ((Ap ⊗ᵥ Bp) ⊗ᵥ Up)) T - p.cond (U ⊗ᵥ Up) T := by
    rw [eq_sub_iff_add_eq,← cond_pair_chain]
    apply p.cond_ext _ (fun _ _ => Iff.rfl)
    simp [pair, and_assoc,and_left_comm]
  rw [h]
  unfold CMI
  rw [cond_pair_chain p (A ⊗ᵥ B) U T, cond_pair_chain p (Ap ⊗ᵥ Bp) Up T]
  ring

theorem paired_cond_bound (A : ω → α) (U : ω → γ)
    (Ap : ω → α') (Up : ω → γ') (T : ω → τ) :
    p.cond (A ⊗ᵥ Ap) ((U ⊗ᵥ Up) ⊗ᵥ T)
      ≤ p.cond A (U ⊗ᵥ T) + p.cond Ap (Up ⊗ᵥ T) := by
  apply (p.cond_subadd _ _ _).trans
  apply add_le_add
  · apply cond_le_cond
    intro i j h
    simp only [pair,Prod.mk.injEq] at *
    exact ⟨h.1.1,h.2⟩
  · apply cond_le_cond
    intro i j h
    simp only [pair,Prod.mk.injEq] at *
    exact ⟨h.1.2,h.2⟩

theorem cross_info (A : ω → α) (B : ω → β) (U : ω → γ)
    (Ap : ω → α') (Bp : ω → β') (Up : ω → γ') (T : ω → τ) :
    p.CMI (A ⊗ᵥ Ap) (B ⊗ᵥ Bp) ((U ⊗ᵥ Up) ⊗ᵥ T) + p.CMI U Up T ≤
    p.CMI A B (U ⊗ᵥ T) + p.CMI Ap Bp (Up ⊗ᵥ T)
    + p.CMI ((A ⊗ᵥ B) ⊗ᵥ U) ((Ap ⊗ᵥ Bp) ⊗ᵥ Up) T := by
  have e := p.cross_info_identity A B U Ap Bp Up T
  have ha := p.paired_cond_bound A U Ap Up T
  have hb := p.paired_cond_bound B U Bp Up T
  unfold CMI at *
  linarith only [e,ha,hb]

theorem tuple_info (E : ω → α) (Ep : ω → β) (U : ω → γ)
    (Up : ω → σ) (T : ω → τ) :
    p.CMI E Ep T + p.CMI (E ⊗ᵥ Ep) (U ⊗ᵥ Up) T =
      p.CMI E U T + p.CMI Ep Up T +
        p.CMI (E ⊗ᵥ U) (Ep ⊗ᵥ Up) T - p.CMI U Up T := by
  have e : p.cond ((E ⊗ᵥ Ep) ⊗ᵥ U ⊗ᵥ Up) T =
        p.cond ((E ⊗ᵥ U) ⊗ᵥ Ep ⊗ᵥ Up) T := by
    apply p.cond_ext _ (fun _ _ => Iff.rfl)
    simp [pair,and_assoc,and_left_comm]
  unfold CMI
  rw [e]
  ring

end Law
end Cyclic

end

/-! ## 4. Conditional data processing for explicit random draws -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

def extend (p : Law ω) (k : ω → Law α) : Law (ω × α) :=
  p.bind fun i => (k i).map fun a => (i,a)

variable (p : Law ω)

@[simp] theorem avg_extend (k : ω → Law α) (f : ω × α → ℝ) :
    (p.extend k).avg f = p.avg fun i => (k i).avg fun a => f (i,a) := by
  simp [extend]

theorem mass_extend (k : ω → Law α) (i : ω) (a : α) :
    (p.extend k).mass (i,a) = p.mass i * (k i).mass a := by
  change p.avg (fun j => ((k j).map (fun b => (j,b))).mass (i,a)) = _
  simp [avg,mass_map,ite_and]

@[simp] theorem extend_fst (k : ω → Law α) : (p.extend k).map Prod.fst = p := by
  apply avg_ext
  intro f
  simp

@[simp] theorem map_old (k : ω → Law α) (X : ω → β) :
    (p.extend k).map (X ∘ Prod.fst) = p.map X := by
  apply avg_ext
  intro f
  simp

@[simp] theorem ent_map (X : ω → α) (Y : α → β) :
    (p.map X).ent Y = p.ent (Y ∘ X) := by
  simp [ent,Function.comp_def]

@[simp] theorem cond_map (X : ω → α) (Y : α → β) (Z : α → γ) :
    (p.map X).cond Y Z = p.cond (Y ∘ X) (Z ∘ X) := by
  simp [cond,pair,Function.comp_def]
  rfl

@[simp] theorem CMI_map (X : ω → α) (Y : α → β) (Z : α → γ) (T : α → τ) :
    (p.map X).CMI Y Z T = p.CMI (Y ∘ X) (Z ∘ X) (T ∘ X) := by
  simp [CMI,pair,Function.comp_def]
  rfl

theorem CMI_old (k : ω → Law α) (X : ω → β) (Y : ω → γ) (T : ω → τ) :
    (p.extend k).CMI (X ∘ Prod.fst) (Y ∘ Prod.fst) (T ∘ Prod.fst) = p.CMI X Y T := by
  rw [← CMI_map, extend_fst]

theorem H_extend (k : ω → Law α) :
    (p.extend k).H = p.H + p.avg (fun i => (k i).H) := by
  simp only [H,avg_extend,← avg_add]
  apply avg_congr
  intro i hi
  rw [← avg_const (k i) (-Real.log (p.mass i)),← avg_add]
  apply avg_congr
  intro a ha
  rw [mass_extend,Real.log_mul hi.ne' ha.ne',neg_add]

theorem extend_joint (k : β → Law α) (Y : ω → β) :
    (p.extend (k ∘ Y)).map ((Y ∘ Prod.fst) ⊗ᵥ Prod.snd) = (p.map Y).extend k := by
  apply avg_ext
  intro f
  simp [pair]

theorem cond_extend (k : β → Law α) (Y : ω → β) :
    (p.extend (k ∘ Y)).cond Prod.snd (Y ∘ Prod.fst) = p.avg (fun i => (k (Y i)).H) := by
  rw [cond, ent_swap,ent,ent,extend_joint,H_extend,avg_map,map_old]
  ring

theorem CMI_kernel (k : β → Law α) (Y : ω → β) (Z : ω → γ) :
    (p.extend (k ∘ Y)).CMI Prod.snd (Z ∘ Prod.fst) (Y ∘ Prod.fst) = 0 := by
  rw [CMI_as_drop,cond_extend]
  have h := p.cond_extend (k ∘ Prod.snd) (Z ⊗ᵥ Y)
  exact sub_eq_zero.mpr h.symm

theorem CMI_draw (k : β × τ → Law α) (X : ω → β) (Y : ω → γ) (T : ω → τ) :
    (p.extend (k ∘ (X ⊗ᵥ T))).CMI Prod.snd (Y ∘ Prod.fst) (T ∘ Prod.fst)
      ≤ p.CMI X Y T := by
  let q := p.extend (k ∘ (X ⊗ᵥ T))
  have h0 : q.CMI (Y ∘ Prod.fst) Prod.snd ((X ∘ Prod.fst) ⊗ᵥ (T ∘ Prod.fst)) = 0 := by
    rw [CMI_swap]
    exact p.CMI_kernel k (X ⊗ᵥ T) Y
  rw [CMI_swap]
  refine (q.CMI_second (Y ∘ Prod.fst) Prod.snd (X ∘ Prod.fst) (T ∘ Prod.fst)).trans ?_
  rw [CMI_chain, h0, add_zero, CMI_swap]
  exact (p.CMI_old _ X Y T).le

theorem CMI_coarsen {X : ω → α} {Y : ω → β} {U : ω → γ} {V : ω → σ}
    (T : ω → τ) (hx : determines X U) (hy : determines Y V) :
    p.CMI U V T ≤ p.CMI X Y T := by
  calc
    _ ≤ p.CMI U Y T := by
      rw [CMI_as_drop,CMI_as_drop]
      apply sub_le_sub_left
      apply cond_le_cond
      intro i j h
      rw [pair_eq_iff] at *
      exact ⟨hy i j h.1,h.2⟩
    _ ≤ p.CMI X Y T := by
      rw [CMI_swap,CMI_swap p X,CMI_as_drop,CMI_as_drop]
      apply sub_le_sub_left
      apply cond_le_cond
      intro i j h
      rw [pair_eq_iff] at *
      exact ⟨hx i j h.1,h.2⟩

def parallel (l : ω → Law α) (r : ω → Law β) : Law ((ω × α) × β) :=
  (p.extend l).extend (r ∘ Prod.fst)

def base (i : (ω × α) × β) := i.1.1
def left (i : (ω × α) × β) := i.1.2
def right (i : (ω × α) × β) := i.2

@[simp] theorem avg_parallel (l : ω → Law α) (r : ω → Law β)
    (f : (ω × α) × β → ℝ) :
    (p.parallel l r).avg f =
    p.avg fun i => (l i).avg fun a => (r i).avg fun b => f ((i,a),b) := by
  simp [parallel]

theorem parallel_base (l : ω → Law α) (r : ω → Law β) :
    (p.parallel l r).map base = p := by
  apply avg_ext
  intro f
  simp [base]

theorem parallel_left (l : ω → Law α) (r : ω → Law β) :
    (p.parallel l r).map (base ⊗ᵥ left) = p.extend l := by
  apply avg_ext
  intro f
  simp [base,left,pair]

theorem parallel_right (l : ω → Law α) (r : ω → Law β) :
    (p.parallel l r).map (base ⊗ᵥ right) = p.extend r := by
  apply avg_ext
  intro f
  simp [base,right,pair]

theorem CMI_parallel (l : γ × τ → Law α) (r : σ × τ → Law β)
    (X : ω → γ) (Y : ω → σ) (T : ω → τ) :
    (p.parallel (l ∘ (X ⊗ᵥ T)) (r ∘ (Y ⊗ᵥ T))).CMI left right (T ∘ base)
      ≤ p.CMI X Y T := by
  let q := p.extend (l ∘ (X ⊗ᵥ T))
  rw [CMI_swap]
  refine (q.CMI_draw r (Y ∘ Prod.fst) Prod.snd (T ∘ Prod.fst)).trans ?_
  rw [CMI_swap]
  exact p.CMI_draw l X Y T

end Law
end Cyclic

end

/-! ## 5. Preserving both marginals by separate posterior draws -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

variable (p : Law ω)

theorem map_congr {X Y : ω → α} (h : ∀ i, 0 < p.mass i → X i = Y i) :
    p.map X = p.map Y := by
  apply avg_ext
  intro g
  rw [avg_map,avg_map]
  apply avg_congr
  intro i hi
  rw [h i hi]

theorem parallel_pos (l : ω → Law α) (r : ω → Law β) {x : (ω × α) × β}
    (hx : 0 < (p.parallel l r).mass x) :
    0 < p.mass (base x) ∧ 0 < (l (base x)).mass (left x) ∧ 0 < (r (base x)).mass (right x) := by
  obtain ⟨⟨i,a⟩,b⟩ := x
  simp only [parallel,mass_extend,Function.comp_apply] at hx
  have hi := pos_of_mul_pos_left hx ((r i).nn b)
  exact ⟨pos_of_mul_pos_left hi ((l i).nn a),pos_of_mul_pos_right hi (p.nn i),
    pos_of_mul_pos_right hx (mul_nonneg (p.nn i) ((l i).nn a))⟩

abbrev Redraw (ω : Type) := (ω × ω) × ω

def redraw (X : ω → α) (Y : ω → β) : Law (Redraw ω) :=
  p.parallel (p.post X ∘ X) (p.post Y ∘ Y)

theorem redraw_base (X : ω → α) (Y : ω → β) : (p.redraw X Y).map base = p :=
  p.parallel_base _ _

theorem redraw_left (X : ω → α) (Y : ω → β) : (p.redraw X Y).map left = p := by
  apply avg_ext
  intro g
  simp only [redraw,avg_map,avg_parallel,left,avg_const,Function.comp_apply]
  simpa only [avg_map] using p.avg_post X (fun _ => g)

theorem redraw_right (X : ω → α) (Y : ω → β) : (p.redraw X Y).map right = p := by
  apply avg_ext
  intro g
  simp only [redraw,avg_map,avg_parallel,right,avg_const,Function.comp_apply]
  simpa only [avg_map] using p.avg_post Y (fun _ => g)

theorem redraw_pos (X : ω → α) (Y : ω → β) {x : Redraw ω}
    (hx : 0 < (p.redraw X Y).mass x) :
    X (left x) = X (base x) ∧ Y (right x) = Y (base x) ∧
    0 < p.mass (base x) ∧ 0 < p.mass (left x) ∧ 0 < p.mass (right x) := by
  obtain ⟨hi,hl,hr⟩ := p.parallel_pos (p.post X ∘ X) (p.post Y ∘ Y) hx
  obtain ⟨h1,h2⟩ := p.post_support X (p.mass_map_pos X hi) hl
  obtain ⟨h3,h4⟩ := p.post_support Y (p.mass_map_pos Y hi) hr
  exact ⟨h1,h3,hi,h2,h4⟩

theorem redraw_joint_left (X : ω → α) (Y : ω → β) (T : ω → τ)
    (D : ω → γ) (h : determines X T) :
    (p.redraw X Y).map ((D ∘ left) ⊗ᵥ (T ∘ base)) = p.map (D ⊗ᵥ T) := by
  calc
    _ = (p.redraw X Y).map ((D ⊗ᵥ T) ∘ left) := by
      apply map_congr
      intro i hi
      have e := h _ _ (p.redraw_pos X Y hi).1
      simp [pair,e]
    _ = _ := ((p.redraw X Y).map_map left (D ⊗ᵥ T)).symm.trans (by rw [redraw_left])

theorem redraw_joint_right (X : ω → α) (Y : ω → β) (T : ω → τ)
    (D : ω → γ) (h : determines Y T) :
    (p.redraw X Y).map ((D ∘ right) ⊗ᵥ (T ∘ base)) = p.map (D ⊗ᵥ T) := by
  calc
    _ = (p.redraw X Y).map ((D ⊗ᵥ T) ∘ right) := by
      apply map_congr
      intro i hi
      have e := h _ _ (p.redraw_pos X Y hi).2.1
      simp [pair,e]
    _ = _ := ((p.redraw X Y).map_map right (D ⊗ᵥ T)).symm.trans (by rw [redraw_right])

theorem redraw_information (X : ω → α) (Y : ω → β) (T : ω → τ)
    (D : ω → γ) (Dp : ω → σ) :
    (p.redraw (X ⊗ᵥ T) (Y ⊗ᵥ T)).CMI (D ∘ left) (Dp ∘ right) (T ∘ base)
      ≤ p.CMI X Y T := by
  have h := p.CMI_parallel (p.post (X ⊗ᵥ T)) (p.post (Y ⊗ᵥ T)) X Y T
  apply le_trans _ h
  exact CMI_coarsen _ _ (fun _ _ e => congrArg D e) (fun _ _ e => congrArg Dp e)

end Law
end Cyclic

end

/-! ## 6. The relative entropy cost of selecting a pair of labels -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

def CKL (p : Law ω) (X : ω → α) (T : ω → τ) (r : Law α) : ℝ :=
  (p.map T).avg (fun t => ((p.post T t).map X).KL r)

def dominated (p : Law ω) (X : ω → α) (r : Law α) : Prop :=
  ∀ i, 0 < p.mass i → 0 < r.mass (X i)

variable (p : Law ω)

theorem CKL_expand (X : ω → α) (T : ω → τ) (r : Law α) :
    p.CKL X T r = p.avg (fun i => -Real.log (r.mass (X i))) - p.cond X T := by
  simp only [CKL,KL,avg_map,chain,ent,avg_sub]
  have h := p.avg_post T (fun _ i => -Real.log (r.mass (X i)))
  rw [avg_map] at h
  rw [h]

theorem CKL_map (X : ω → α) (Y : α → β) (T : α → τ) (r : Law β) :
    (p.map X).CKL Y T r = p.CKL (Y ∘ X) (T ∘ X) r := by
  simp [CKL_expand]

theorem CKL_refine (X : ω → α) (Y : ω → β) (T : ω → τ) (r : Law α) :
    p.CKL X (Y ⊗ᵥ T) r = p.CKL X T r + p.CMI X Y T := by
  rw [CMI_as_drop, CKL_expand,CKL_expand]
  ring

theorem cross_log (E : ω → α) (Ep : ω → β) (r : Law α) (rp : Law β)
    (he : p.dominated E r) (hep : p.dominated Ep rp) :
    p.avg (fun i => -Real.log ((r.prod rp).mass ((E ⊗ᵥ Ep) i))) =
      p.avg (fun i => -Real.log (r.mass (E i))) +
      p.avg (fun i => -Real.log (rp.mass (Ep i))) := by
  rw [← avg_add]
  apply avg_congr
  intro i hi
  simp only [pair,prod_mass,Real.log_mul (he i hi).ne' (hep i hi).ne',neg_add]

theorem CKL_prod (E : ω → α) (Ep : ω → β) (T : ω → τ) (r : Law α) (rp : Law β)
    (he : p.dominated E r) (hep : p.dominated Ep rp) :
    p.CKL (E ⊗ᵥ Ep) T (r.prod rp) =
      p.CKL E T r + p.CKL Ep T rp + p.CMI E Ep T := by
  simp only [CKL_expand, CMI]
  rw [cross_log p E Ep r rp he hep]
  ring

theorem merge_CKL_exact (E : ω → α) (Ep : ω → β) (U : ω → γ)
    (Up : ω → σ) (T : ω → τ) (r : Law α) (rp : Law β)
    (he : p.dominated E r) (hep : p.dominated Ep rp) :
    p.CKL (E ⊗ᵥ Ep) ((U ⊗ᵥ Up) ⊗ᵥ T) (r.prod rp) =
      p.CKL E T r + p.CKL Ep T rp + p.CMI E U T + p.CMI Ep Up T +
      p.CMI (E ⊗ᵥ U) (Ep ⊗ᵥ Up) T - p.CMI U Up T := by
  rw [CKL_refine,CKL_prod p E Ep T r rp he hep,add_assoc,tuple_info]
  ring

theorem map_dominated (X : ω → α) (Y : α → β) (r : Law β)
    (hd : (p.map X).dominated Y r) : p.dominated (Y ∘ X) r :=
  fun _ hi => hd _ (p.mass_map_pos X hi)

theorem dominated_prod (E : ω → α) (Ep : ω → β) (r : Law α) (rp : Law β)
    (he : p.dominated E r) (hep : p.dominated Ep rp) :
    p.dominated (E ⊗ᵥ Ep) (r.prod rp) := by
  intro i hi
  rw [pair,prod_mass]
  exact mul_pos (he i hi) (hep i hi)

end Law
end Cyclic

end

/-! ## 7. Information bounds for the two posterior draws -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ ξ η σ τ G G' L R : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype ξ] [Fintype η] [Fintype σ] [Fintype τ] [Fintype G] [Fintype G'] [Fintype L] [Fintype R]

variable (p : Law ω)

def recouple (A : ω → α) (B : ω → β) (U : ω → γ)
    (Ap : ω → ξ) (Bp : ω → η) (Up : ω → σ) (T : ω → τ) : Law (Redraw ω) :=
  p.redraw ((A ⊗ᵥ Ap) ⊗ᵥ (U ⊗ᵥ Up) ⊗ᵥ T) ((B ⊗ᵥ Bp) ⊗ᵥ (U ⊗ᵥ Up) ⊗ᵥ T)

theorem recouple_bound (A : ω → α) (B : ω → β) (U : ω → γ)
    (Ap : ω → ξ) (Bp : ω → η) (Up : ω → σ) (T : ω → τ)
    (D : ω → G) (Dp : ω → G') :
    (p.recouple A B U Ap Bp Up T).CMI (D ∘ left) (Dp ∘ right)
        (((U ⊗ᵥ Up) ⊗ᵥ T) ∘ base) ≤
    p.CMI A B (U ⊗ᵥ T) + p.CMI Ap Bp (Up ⊗ᵥ T) +
      p.CMI ((A ⊗ᵥ B) ⊗ᵥ U) ((Ap ⊗ᵥ Bp) ⊗ᵥ Up) T := by
  exact (p.redraw_information (A ⊗ᵥ Ap) (B ⊗ᵥ Bp) ((U ⊗ᵥ Up) ⊗ᵥ T) D Dp).trans
    ((le_add_of_nonneg_right (p.CMI_nonneg U Up T)).trans (p.cross_info A B U Ap Bp Up T))

theorem recouple_CKL (A : ω → α) (B : ω → β) (U : ω → γ)
    (Ap : ω → ξ) (Bp : ω → η) (Up : ω → σ) (T : ω → τ)
    (E : ω → L) (Ep : ω → R) (r : Law L) (rp : Law R)
    (he : p.dominated E r) (hep : p.dominated Ep rp) :
    (p.recouple A B U Ap Bp Up T).CKL ((E ⊗ᵥ Ep) ∘ base)
        (((U ⊗ᵥ Up) ⊗ᵥ T) ∘ base) (r.prod rp) ≤
    p.CKL E T r + p.CKL Ep T rp + p.CMI E U T + p.CMI Ep Up T +
      p.CMI (E ⊗ᵥ U) (Ep ⊗ᵥ Up) T := by
  rw [← CKL_map,recouple,redraw_base,merge_CKL_exact p E Ep U Up T r rp he hep]
  exact sub_le_self _ (p.CMI_nonneg _ _ _)

variable {W W' : Type} [Fintype W] [Fintype W']

theorem recouple_budget (A : ω → α) (B : ω → β) (U : ω → γ)
    (Ap : ω → ξ) (Bp : ω → η) (Up : ω → σ) (T : ω → τ)
    (D : ω → G) (Dp : ω → G') (E : ω → L) (Ep : ω → R) (r : Law L) (rp : Law R)
    (X : ω → W) (Xp : ω → W')
    (he : p.dominated E r) (hep : p.dominated Ep rp)
    (hx : determines X ((A ⊗ᵥ B) ⊗ᵥ E ⊗ᵥ U))
    (hxp : determines Xp ((Ap ⊗ᵥ Bp) ⊗ᵥ Ep ⊗ᵥ Up))
    {j b d t : ℝ} (hj : p.CMI X Xp T ≤ j)
    (hb : p.CMI A B (U ⊗ᵥ T) ≤ b) (hbp : p.CMI Ap Bp (Up ⊗ᵥ T) ≤ b)
    (hd : p.CKL E T r ≤ d) (hdp : p.CKL Ep T rp ≤ d)
    (ht : p.CMI E U T ≤ t) (htp : p.CMI Ep Up T ≤ t) :
    let p' := p.recouple A B U Ap Bp Up T
    let T' := ((U ⊗ᵥ Up) ⊗ᵥ T) ∘ base
    p'.CMI (D ∘ left) (Dp ∘ right) T' ≤ j + 2*b ∧
    p'.CKL ((E ⊗ᵥ Ep) ∘ base) T' (r.prod rp) ≤ 2*d + 2*t + j := by
  constructor
  · refine (p.recouple_bound A B U Ap Bp Up T D Dp).trans ?_
    have h : p.CMI ((A ⊗ᵥ B) ⊗ᵥ U) ((Ap ⊗ᵥ Bp) ⊗ᵥ Up) T ≤ j := by
      apply le_trans _ hj
      apply CMI_coarsen
      · intro i k eq
        have hv := hx i k eq
        simp only [pair_eq_iff] at *
        exact ⟨hv.1,hv.2.2⟩
      · intro i k eq
        have hv := hxp i k eq
        simp only [pair_eq_iff] at *
        exact ⟨hv.1,hv.2.2⟩
    linarith only [h,hb,hbp]
  · refine (p.recouple_CKL A B U Ap Bp Up T E Ep r rp he hep).trans ?_
    have h : p.CMI (E ⊗ᵥ U) (Ep ⊗ᵥ Up) T ≤ j := by
      apply le_trans _ hj
      exact p.CMI_coarsen T (fun i k e => congrArg Prod.snd (hx i k e))
        (fun i k e => congrArg Prod.snd (hxp i k e))
    linarith only [h,hd,hdp,ht,htp]

end Law
end Cyclic

end

/-! ## 8. Entropy of sums, differences, and the Ruzsa triangle inequality -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

theorem map_comp (p : Law ω) (f : ω → α) (g : α → β) :
    p.map (g ∘ f) = (p.map f).map g := (p.map_map f g).symm

theorem H_map_inj (p : Law ω) (f : ω → α) (hf : Function.Injective f) :
    (p.map f).H = p.H := by
  rw [← ent_id p]
  exact p.ent_eq (X := f) (fun _ _ => hf.eq_iff)

theorem prod_H (p : Law α) (q : Law β) : (p.prod q).H = p.H + q.H := by
  simpa only [prod,extend,avg_const,Function.comp_def] using p.H_extend (fun _ => q)

@[simp] theorem prod_fst (p : Law α) (q : Law β) : (p.prod q).map Prod.fst = p := by
  exact p.extend_fst (fun _ => q)

@[simp] theorem prod_snd (p : Law α) (q : Law β) : (p.prod q).map Prod.snd = q := by
  apply avg_ext
  intro g
  simp

theorem prod_old (p : Law ω) (q : Law α) (X : ω → β) :
    (p.prod q).map (X ∘ Prod.fst) = p.map X := by
  rw [map_comp,prod_fst]

theorem cond_fresh (p : Law ω) (q : Law α) (Y : ω → β) :
    (p.prod q).cond Prod.snd (Y ∘ Prod.fst) = q.H := by
  simpa only [prod,extend,avg_const,Function.comp_def] using p.cond_extend (fun _ => q) Y

theorem fresh_bound (p : Law ω) (q : Law α) (Y : ω → β) (F : ω × α → γ)
    (h : ∀ i a b, F (i,a) = F (i,b) → a = b) :
    q.H ≤ (p.prod q).cond F (Y ∘ Prod.fst) := by
  have e : (p.prod q).cond F Prod.fst = q.H := by
    rw [← p.cond_fresh q (fun x => x)]
    unfold cond
    change (p.prod q).ent (F ⊗ᵥ Prod.fst) - (p.prod q).ent Prod.fst =
       (p.prod q).ent (Prod.snd ⊗ᵥ Prod.fst) - (p.prod q).ent Prod.fst
    congr 1
    apply ent_eq
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [pair_eq_iff]
    exact ⟨fun ⟨e,hij⟩ => by subst j; exact ⟨h i a b e,rfl⟩,
      fun ⟨hab,hij⟩ => by subst j; subst b; exact ⟨rfl,rfl⟩⟩
  rw [← e]
  exact (p.prod q).cond_le_cond _ (fun _ _ eq => congrArg Y eq)

theorem independent_pair (p : Law α) (q : Law β) (X : α → γ) (Y : β → σ) :
    (p.prod q).map (fun z => (X z.1,Y z.2)) = (p.map X).prod (q.map Y) := by
  apply avg_ext
  intro g
  simp

theorem ent_cond_inj (p : Law ω) {X : ω → α} {Y : ω → β} (T : ω → τ)
    (he : ∀ i j, T i = T j → (X i = X j ↔ Y i = Y j)) :
    p.cond X T = p.cond Y T := by
  unfold cond
  rw [p.ent_eq (X := X ⊗ᵥ T) (Y := Y ⊗ᵥ T) ?_]
  intro i j
  simp only [pair_eq_iff]
  exact ⟨fun h => ⟨(he _ _ h.2).mp h.1,h.2⟩,fun h => ⟨(he _ _ h.2).mpr h.1,h.2⟩⟩

variable {G : Type} [Fintype G] [AddCommGroup G]

def conv (p q : Law G) : Law G := (p.prod q).map fun x => x.1 + x.2
def opp (p : Law G) : Law G := p.map (-·)
def dif (p q : Law G) : Law G := p.conv q.opp
def cost (p q : Law G) := (p.conv q).H - p.H
def rd (p q : Law G) := (p.dif q).H - (p.H + q.H)/2

variable (p q r : Law G)

@[simp] theorem avg_conv (f : G → ℝ) :
    (p.conv q).avg f = p.avg (fun x => q.avg (fun y => f (x+y))) := by simp [conv]

@[simp] theorem avg_opp (f : G → ℝ) :
    p.opp.avg f = p.avg (fun x => f (-x)) := by simp [opp]

@[simp] theorem avg_dif (f : G → ℝ) :
    (p.dif q).avg f = p.avg (fun x => q.avg (fun y => f (x-y))) := by
  simp [dif,sub_eq_add_neg]

theorem conv_comm : p.conv q = q.conv p := by
  apply avg_ext
  intro f
  rw [avg_conv,avg_conv,avg_swap]
  simp only [add_comm]

theorem conv_assoc : (p.conv q).conv r = p.conv (q.conv r) := by
  apply avg_ext
  intro f
  simp [add_assoc]

@[simp] theorem opp_opp : p.opp.opp = p := by
  apply avg_ext
  intro f
  simp

@[simp] theorem H_opp : p.opp.H = p.H := H_map_inj p (-·) neg_injective

theorem opp_conv : (p.conv q).opp = p.opp.conv q.opp := by
  apply avg_ext
  intro f
  simp [add_comm]

theorem opp_dif : (p.dif q).opp = q.dif p := by
  rw [dif,opp_conv,opp_opp,conv_comm]
  rfl

theorem rd_swap : p.rd q = q.rd p := by
  rw [rd,rd,← p.opp_dif q,H_opp,add_comm]

theorem rd_self : p.rd p = (p.dif p).H - p.H := by unfold rd; ring

theorem cost_nonneg : 0 ≤ p.cost q := by
  have h := q.fresh_bound p (fun _ => ()) (fun u => u.1 + u.2)
    (fun i a b e => add_left_cancel e)
  rw [cost, conv_comm]
  exact sub_nonneg.mpr (h.trans ((q.prod p).cond_le _ _))

theorem rd_nonneg : 0 ≤ p.rd q := by
  have h := p.cost_nonneg q.opp
  have h' := q.cost_nonneg p.opp
  change 0 ≤ (p.dif q).H - p.H at h
  change 0 ≤ (q.dif p).H - q.H at h'
  rw [← opp_dif, H_opp] at h'
  unfold rd
  linarith

theorem cost_le_twice_rd : p.cost q ≤ 2 * p.rd q.opp := by
  have h := q.cost_nonneg p
  unfold rd dif cost at *
  rw [opp_opp,H_opp]
  rw [conv_comm q p] at h
  linarith

theorem rd_triangle : p.rd r ≤ p.rd q + q.rd r := by
  let l := p.prod r
  let Z := fun a : G × G => a.1 - a.2
  let X := fun a : (G × G) × G => a.1.1 - a.2
  let Y := fun a : (G × G) × G => a.2 - a.1.2
  have h : q.H ≤ (l.prod q).cond (X ⊗ᵥ Y) (Z ∘ Prod.fst) := by
    apply fresh_bound
    intro a i j e
    have ex : a.1 - i = a.1 - j := ((pair_eq_iff X Y _ _).mp e).1
    rw [sub_eq_add_neg,sub_eq_add_neg] at ex
    exact neg_injective (add_left_cancel ex)
  have e : (l.prod q).ent ((X ⊗ᵥ Y) ⊗ᵥ (Z ∘ Prod.fst)) = (l.prod q).ent (X ⊗ᵥ Y) := by
    apply ent_eq
    intro a b
    rw [pair_eq_iff]
    refine ⟨And.left,fun hxy => ⟨hxy,?_⟩⟩
    have hz (w : (G × G) × G) : Z w.1 = X w + Y w := by
      dsimp [X,Y,Z]
      abel
    rw [pair_eq_iff] at hxy
    exact (hz a).trans ((congrArg₂ (· + ·) hxy.1 hxy.2).trans (hz b).symm)
  have hX : (l.prod q).map X = p.dif q := by
    apply avg_ext
    intro f
    simp [l,X]
  have hY : (l.prod q).map Y = q.dif r := by
    apply avg_ext
    intro f
    simp only [avg_map,avg_prod,avg_dif,Y,avg_const,l]
    rw [avg_swap]
  have hZ : (l.prod q).map (Z ∘ Prod.fst) = p.dif r := by
    apply avg_ext
    intro f
    simp [l,Z]
  unfold cond at h
  rw [e] at h
  have hxy := (l.prod q).subadd X Y
  unfold ent at h hxy
  rw [hZ] at h
  rw [hX,hY] at hxy
  unfold rd
  linarith

theorem comparison : p.cost r ≤ q.cost r + 2 * p.rd q := by
  have h := p.rd_triangle q r.opp
  have hq := q.cost_nonneg p.opp
  change 0 ≤ (q.dif p).H - q.H at hq
  rw [← opp_dif,H_opp] at hq
  unfold rd at h
  simp only [dif,opp_opp] at h
  unfold dif at hq
  unfold rd cost dif
  linarith

end Law
end Cyclic

end

/-! ## 9. Data processing under additive noise -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (p : Law ω)

theorem MI_as_drop (X : ω → α) (Y : ω → β) :
    p.MI X Y = p.ent X - p.cond X Y := by unfold MI cond; ring

theorem MI_swap (X : ω → α) (Y : ω → β) :
    p.MI X Y = p.MI Y X := by rw [MI,MI,ent_swap,add_comm]

theorem cond_prod_right (q : Law α) (X : ω → β) (Y : ω → γ) :
    (p.prod q).cond (X ∘ Prod.fst) ((Y ∘ Prod.fst) ⊗ᵥ Prod.snd) = p.cond X Y := by
  have e : (p.prod q).ent ((X ∘ Prod.fst) ⊗ᵥ (Y ∘ Prod.fst) ⊗ᵥ Prod.snd) =
      ((p.map (X ⊗ᵥ Y)).prod q).H := by
    rw [← ent_assoc]
    change ((p.prod q).map (((X ⊗ᵥ Y) ∘ Prod.fst) ⊗ᵥ Prod.snd)).H = _
    exact congrArg H (p.extend_joint (fun _ => q) (X ⊗ᵥ Y))
  have d : (p.prod q).ent ((Y ∘ Prod.fst) ⊗ᵥ Prod.snd) =
      ((p.map Y).prod q).H := by
    exact congrArg H (p.extend_joint (fun _ => q) Y)
  rw [cond,e,d,prod_H,prod_H]
  unfold cond ent
  ring

theorem data_proc (q : Law α) (X : ω → β) (Y : ω → γ)
    (V : ω × α → σ) (h : determines ((X ∘ Prod.fst) ⊗ᵥ Prod.snd) V) :
    (p.prod q).MI (Y ∘ Prod.fst) V ≤ p.MI Y X := by
  rw [MI_as_drop,MI_as_drop]
  have e : (p.prod q).ent (Y ∘ Prod.fst) = p.ent Y := congrArg H (p.prod_old q Y)
  rw [e]
  apply sub_le_sub_left
  exact (p.cond_prod_right q Y X).symm.le.trans ((p.prod q).cond_le_cond _ h)

def observe (X : ω → G) (z : ω × G) := X z.1 + z.2

theorem obs_law (N : Law G) (X : ω → G) :
    (p.prod N).map (observe X) = (p.map X).conv N := by
  apply avg_ext
  intro f
  simp [observe]

theorem obs_information (N : Law G) (X : ω → G) (Y : ω → α) :
    (p.prod N).MI (Y ∘ Prod.fst) (observe X) ≤ p.MI Y X := by
  apply data_proc
  intro i j h
  rw [pair_eq_iff] at h
  exact congrArg₂ (· + ·) h.1 h.2

theorem coupled (N : Law G) (X Y : ω → G) :
    N.cost (p.map X) ≤ p.MI X Y + N.cost (p.map (fun i => X i - Y i)) := by
  let q := p.prod N
  let R := Y ∘ (@Prod.fst ω G)
  let Z := observe X
  let D := fun i => X i - Y i
  have h : q.MI Z R ≤ p.MI X Y := by
    rw [MI_swap, MI_swap p X]
    exact p.obs_information N X Y
  have e : q.cond Z R = q.cond (observe D) R := by
    apply ent_cond_inj
    intro i j he
    have t (a : ω × G) : observe D a = Z a - R a := by
      simp only [D,Z,R,observe,Function.comp_apply]
      abel
    rw [t,t,he]
    simp
  rw [MI_as_drop,e] at h
  have d := q.cond_le (observe D) R
  rw [cost,cost,conv_comm,conv_comm N]
  rw [← obs_law, ← obs_law]
  change q.ent Z - N.H ≤ p.MI X Y + (q.ent (observe D) - N.H)
  linarith only [h,d]

theorem MI_joint (X : ω → α) (Z : ω → β) :
    p.MI X Z = (p.map (X ⊗ᵥ Z)).MI Prod.fst Prod.snd := by
  unfold MI
  rw [ent_map,ent_map,ent_map]
  rfl

theorem cost_mi (Q N : Law G) :
    (Q.prod N).MI Prod.fst (fun a => a.1 + a.2) = N.cost Q := by
  let Y : G × G → G := fun a => a.1 + a.2
  have e : (Q.prod N).cond Y Prod.fst = N.H := by
    have he : (Q.prod N).cond Y Prod.fst = (Q.prod N).cond Prod.snd Prod.fst := by
      apply ent_cond_inj
      intro i j h
      simp [Y,h]
    exact he.trans (Q.cond_fresh N (fun x => x))
  rw [MI_swap,MI_as_drop,e,cost,conv_comm]
  rfl

theorem diminish (P Q R : Law G) : (P.conv Q).cost R ≤ P.cost R := by
  let W := R.prod P
  let Y : G × G → G := fun a => a.1+a.2
  have h := W.obs_information Q Y Prod.fst
  rw [cost_mi] at h
  have e : (W.prod Q).map ((Prod.fst ∘ Prod.fst) ⊗ᵥ observe Y) =
      (R.prod (P.conv Q)).map (Prod.fst ⊗ᵥ (fun a => a.1 + a.2)) := by
    apply avg_ext
    intro f
    simp [pair,W,observe,Y,add_assoc]
  rw [MI_joint (W.prod Q),e,← MI_joint,cost_mi] at h
  exact h

end Law
end Cyclic

end

/-! ## 10. Adding an arbitrarily dependent error with an independent auxiliary mask -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (p : Law ω)

theorem mask (Z M : Law G) (X Y : ω → G) :
    Z.cost (p.map (fun i => X i + Y i)) ≤
    Z.cost (p.map X) + (Z.cost M + M.cost (p.map Y).opp) := by
  let P := p.prod Z
  let D : ω × G → G := fun i => X i.1 + Y i.1 + i.2
  let A : (ω × G) × G → G := fun i => X i.1.1 + i.1.2 + i.2
  let B : (ω × G) × G → G := fun i => Y i.1.1 - i.2
  have h : M.H ≤ (P.prod M).cond (A ⊗ᵥ B) (D ∘ Prod.fst) := by
    apply fresh_bound
    intro a i j e
    exact add_left_cancel ((pair_eq_iff A B _ _).mp e).1
  have e : (P.prod M).ent ((A ⊗ᵥ B) ⊗ᵥ (D ∘ Prod.fst)) = (P.prod M).ent (A ⊗ᵥ B) := by
    apply ent_eq
    intro a b
    rw [pair_eq_iff]
    refine ⟨And.left,fun hab => ⟨hab,?_⟩⟩
    have hd (w : (ω × G) × G) : D w.1 = A w + B w := by
      dsimp [A,B,D]
      abel
    rw [pair_eq_iff] at hab
    exact (hd a).trans ((congrArg₂ (· + ·) hab.1 hab.2).trans (hd b).symm)
  have ha : (P.prod M).map A = ((p.map X).conv Z).conv M := by
    apply avg_ext
    intro f
    simp [A,P]
  have hb : (P.prod M).map B = (p.map Y).dif M := by
    apply avg_ext
    intro f
    simp [B,P]
  have hd : (P.prod M).map (D ∘ Prod.fst) = (p.map (fun i => X i + Y i)).conv Z := by
    apply avg_ext
    intro f
    simp [D,P]
  rw [cond,e] at h
  have h1 := (P.prod M).subadd A B
  unfold ent at h h1
  rw [ha,hb,← opp_dif M,H_opp] at h1
  rw [hd] at h
  have h2 := Z.diminish (p.map X) M
  rw [conv_comm (p.map X)] at h1
  rw [conv_comm _ Z] at h
  unfold cost at *
  unfold dif at h1
  linarith only [h,h1,h2]

def Affordable (Z N : Law G) (b : ℝ) : Prop :=
  ∃ M : Law G, Z.cost M + M.cost N.opp ≤ b

theorem cost_opp (Z N : Law G) : Z.opp.cost N.opp = Z.cost N := by
  rw [cost, cost, ← opp_conv, H_opp, H_opp]

theorem Affordable.neg {Z N : Law G} {b : ℝ} (ha : Z.Affordable N b)
    (hz : Z.opp = Z) : Z.Affordable N.opp b := by
  obtain ⟨M,hm⟩ := ha
  refine ⟨M.opp,?_⟩
  rw [cost_opp M N.opp,← cost_opp Z,opp_opp,hz]
  exact hm

theorem map_neg (Y : ω → G) : p.map (fun i => -Y i) = (p.map Y).opp :=
  (p.map_map Y (-·)).symm

theorem cost_increase {Z N : Law G} {b : ℝ} (ha : Z.Affordable N b)
    (X Y : ω → G) (hy : p.map Y = N) :
    Z.cost (p.map (fun i => X i + Y i)) ≤ Z.cost (p.map X) + b := by
  obtain ⟨M,hm⟩ := ha
  exact (p.mask Z M X Y).trans (by rw [hy]; exact add_le_add_right hm _)

theorem two_noises {Z N : Law G} {b : ℝ} (ha : Z.Affordable N b)
    (hz : Z.opp = Z) (X A B : ω → G) (hA : p.map A = N) (hB : p.map B = N) :
    Z.cost (p.map (fun i => X i + (A i - B i))) ≤ Z.cost (p.map X) + 2*b := by
  have h := p.cost_increase (ha.neg hz) (fun i => X i + A i) (fun i => -B i)
    ((p.map_neg B).trans (congrArg opp hB))
  simp only [sub_eq_add_neg,add_assoc] at *
  exact h.trans (by linarith only [p.cost_increase ha X A hA])

end Law
end Cyclic

end

/-! ## 11. The change in error at a single merge -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (p : Law ω)

theorem eight_noises {Z N : Law G} {b : ℝ} (ha : Z.Affordable N b)
    (hz : Z.opp = Z) (X A B C D E F I J : ω → G) (hA : p.map A = N) (hB : p.map B = N)
    (hC : p.map C = N) (hD : p.map D = N) (hE : p.map E = N) (hF : p.map F = N)
    (hI : p.map I = N) (hJ : p.map J = N) :
    Z.cost (p.map (fun i => X i + (A i - B i) + (C i - D i) + (E i - F i) + (I i - J i)))
      ≤ Z.cost (p.map X) + 8*b := by
  let X₁ := fun i => X i + (A i - B i)
  let X₂ := fun i => X₁ i + (C i - D i)
  let X₃ := fun i => X₂ i + (E i - F i)
  have h1 := p.two_noises ha hz X A B hA hB
  have h2 := p.two_noises ha hz X₁ C D hC hD
  have h3 := p.two_noises ha hz X₂ E F hE hF
  have h4 := p.two_noises ha hz X₃ I J hI hJ
  dsimp only [X₃,X₂,X₁] at h2 h3 h4
  linarith only [h1,h2,h3,h4]

def err (Z : Law G) (X Xp : ω → G) : ℝ :=
  Z.cost (p.map fun i => X i - Xp i)

theorem same_map {α β : Type} [Fintype α] [Fintype β] (r : Law α) (f : α → ω)
    (Y : ω → β) (N : Law β) (hf : r.map f = p) (hy : p.map Y = N) :
    r.map (Y ∘ f) = N := by rw [map_comp,hf,hy]

theorem merge_error {Z N : Law G} {b : ℝ}
    (ha : Z.Affordable N b) (hz : Z.opp = Z)
    (X Y Xp Yp A B Ap Bp : ω → G) (U : ω → α) (Up : ω → β) (T : ω → τ)
    (hA : p.map A = N) (hB : p.map B = N) (hAp : p.map Ap = N) (hBp : p.map Bp = N) :
    let q := p.recouple (fun i => X i + A i) (fun i => Y i + B i) U
              (fun i => Xp i + Ap i) (fun i => Yp i + Bp i) Up T
    q.err Z ((fun i => X i - Xp i) ∘ left) ((fun i => Yp i - Y i) ∘ right)
      ≤ p.err Z (fun i => X i + Y i) (fun i => Xp i + Yp i) + 8*b := by
  let O := ((U ⊗ᵥ Up) ⊗ᵥ T)
  let L := ((fun i => X i + A i) ⊗ᵥ (fun i => Xp i + Ap i)) ⊗ᵥ O
  let R := ((fun i => Y i + B i) ⊗ᵥ (fun i => Yp i + Bp i)) ⊗ᵥ O
  let q := p.redraw L R
  let d := fun i => X i + Y i - (Xp i + Yp i)
  have hb : q.map base = p := p.redraw_base L R
  have hl : q.map left = p := p.redraw_left L R
  have hr : q.map right = p := p.redraw_right L R
  have e : q.map (fun i => (X (left i) - Xp (left i)) - (Yp (right i) - Y (right i))) =
      q.map (fun i => (d ∘ base) i + (A (base i) - A (left i)) + (Ap (left i) - Ap (base i))
        + (B (base i) - B (right i)) + (Bp (right i) - Bp (base i))) := by
    apply map_congr
    intro i hi
    obtain ⟨el,er,_⟩ := p.redraw_pos L R hi
    simp only [L,R,pair_eq_iff] at el er
    obtain ⟨⟨h1,h2⟩,_⟩ := el
    obtain ⟨⟨h3,h4⟩,_⟩ := er
    have hh := congrArg₂ (fun a b : G => a-b)
      (congrArg₂ (· - ·) h1 h2) (congrArg₂ (· - ·) h4 h3)
    dsimp only [Function.comp_apply,d]
    calc
      _ = ((X (left i) + A (left i) - (Xp (left i) + Ap (left i))) -
        (Yp (right i) + Bp (right i) - (Y (right i) + B (right i)))) +
        (Ap (left i) - A (left i) + Bp (right i) - B (right i)) := by abel
      _ = _ := by rw [hh]; abel
  have h := q.eight_noises ha hz (d ∘ base) (A ∘ base) (A ∘ left)
    (Ap ∘ left) (Ap ∘ base) (B ∘ base) (B ∘ right) (Bp ∘ right) (Bp ∘ base)
    (p.same_map q _ A _ hb hA) (p.same_map q _ A _ hl hA)
    (p.same_map q _ Ap _ hl hAp) (p.same_map q _ Ap _ hb hAp)
    (p.same_map q _ B _ hb hB) (p.same_map q _ B _ hr hB)
    (p.same_map q _ Bp _ hr hBp) (p.same_map q _ Bp _ hb hBp)
  rw [map_comp q base d,hb] at h
  change Z.cost (q.map (fun i => (X (left i) - Xp (left i)) - (Yp (right i) - Y (right i)))) ≤
    Z.cost (p.map d) + 8*b
  rw [e]
  exact h

end Law
end Cyclic

end

/-! ## 12. Averaging the coupling bound over the transcript -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

def kernel (p : Law ω) (X : ω → α) (T : ω → τ) (k : τ → Law α) :=
  p.map (T ⊗ᵥ X) = (p.map T).extend k

variable (p : Law ω)

theorem kernel_iff (X : ω → α) (T : ω → τ) (k : τ → Law α) :
    p.kernel X T k ↔ ∀ f : τ → α → ℝ, p.avg (fun i => f (T i) (X i)) =
      p.avg (fun i => (k (T i)).avg (f (T i))) := by
  constructor
  · intro h f
    have a := congrArg (fun l => l.avg fun x => f x.1 x.2) h
    simpa only [avg_map,avg_extend,pair] using a
  · intro h
    apply avg_ext
    intro f
    rw [avg_map,avg_extend,avg_map]
    exact h (fun a b => f (a,b))

theorem kernel_post (X : ω → α) (T : ω → τ) :
    p.kernel X T (fun t => (p.post T t).map X) := by
  rw [kernel_iff]
  intro f
  have h := p.avg_post T (fun t i => f t (X i))
  rw [avg_map] at h
  simpa only [avg_map] using h.symm

theorem kernel_comp (X : ω → α) (T : ω → τ) (k : τ → Law α)
    (h : p.kernel X T k) (f : α → β) :
    p.kernel (f ∘ X) T (fun t => (k t).map f) := by
  rw [kernel_iff] at *
  intro g
  simpa only [avg_map,Function.comp_apply] using h (fun t x => g t (f x))

theorem kernel_forget (X : ω → α) (T : ω → τ) (k : τ → Law α)
    (h : p.kernel X T k) (f : τ → β) (g : β → Law α)
    (hk : ∀ i, 0 < p.mass i → k (T i) = g (f (T i))) :
    p.kernel X (f ∘ T) g := by
  rw [kernel_iff] at *
  intro a
  apply (h (fun t x => a (f t) x)).trans
  apply avg_congr
  intro i hi
  rw [hk i hi]
  rfl

theorem cond_kernel (X : ω → α) (T : ω → τ) (k : τ → Law α)
    (h : p.kernel X T k) : p.cond X T = p.avg (fun i => (k (T i)).H) := by
  unfold kernel at h
  rw [cond,ent_swap,ent,h,H_extend,avg_map,ent]
  ring

theorem H_mix (k : ω → Law α) : p.avg (fun i => (k i).H) ≤ (p.bind k).H := by
  have h := (p.extend k).cond_le Prod.snd Prod.fst
  have e : (p.extend k).map Prod.snd = p.bind k := by
    apply avg_ext
    intro f
    simp
  have he : (p.extend k).cond Prod.snd Prod.fst = p.avg (fun i => (k i).H) :=
    p.cond_extend k (fun i => i)
  rwa [he,ent,e] at h

theorem CMI_avg (X : ω → α) (Y : ω → β) (T : ω → τ) :
    p.CMI X Y T = (p.map T).avg (fun t => (p.post T t).MI X Y) := by
  simp only [CMI,MI,chain,avg_sub,avg_add]

theorem avg_post_map (X : ω → α) (T : ω → τ) :
    (p.map T).bind (fun t => (p.post T t).map X) = p.map X := by
  apply avg_ext
  intro f
  rw [avg_bind,avg_map p X]
  simp only [avg_map (p.post T _) X]
  exact p.avg_post T (fun _ i => f (X i))

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem cost_mix (N : Law G) (k : ω → Law G) :
    p.avg (fun i => N.cost (k i)) ≤ N.cost (p.bind k) := by
  have e : N.conv (p.bind k) = p.bind (fun i => N.conv (k i)) := by
    apply avg_ext
    intro f
    simp only [avg_conv,avg_bind]
    rw [avg_swap]
  unfold cost
  rw [avg_sub,avg_const,e]
  exact sub_le_sub (p.H_mix _) le_rfl

def info (N : Law G) (X : ω → G) (T : ω → τ) : ℝ :=
  (p.map T).avg (fun t => N.cost ((p.post T t).map X))

theorem info_coupled (N : Law G) (X Y : ω → G) (T : ω → τ) :
    p.info N X T ≤ p.CMI X Y T + p.err N X Y := by
  rw [info,CMI_avg,err,← p.avg_post_map (fun i => X i - Y i) T]
  refine le_trans ?_ (add_le_add le_rfl ((p.map T).cost_mix N _))
  rw [← avg_add]
  exact (p.map T).avg_mono fun t _ => (p.post T t).coupled N X Y

theorem info_change (N Z : Law G) (X : ω → G) (T : ω → τ) :
    p.info N X T ≤ p.info Z X T + 2*N.rd Z := by
  unfold info
  have h := (p.map T).avg_mono
    (fun t _ => N.comparison Z ((p.post T t).map X))
  rwa [avg_add,avg_const] at h

theorem info_nonneg (N : Law G) (X : ω → G) (T : ω → τ) :
    0 ≤ p.info N X T := (p.map T).le_avg fun _ _ => cost_nonneg _ _

theorem kernel_noise (X : ω → G) (T : ω → τ) (N : Law G) :
    (p.prod N).kernel (observe X) (T ∘ Prod.fst) (fun t => ((p.post T t).map X).conv N) := by
  rw [kernel_iff]
  intro f
  have h := p.kernel_post X T
  rw [kernel_iff] at h
  simpa only [avg_prod,avg_conv,avg_const,Function.comp_apply,observe] using
    h (fun t x => N.avg fun n => f t (x+n))

theorem info_cond (N : Law G) (X : ω → G) (T : ω → τ) :
    p.info N X T = (p.prod N).cond (observe X) (T ∘ Prod.fst) - N.H := by
  rw [cond_kernel _ _ _ _ (p.kernel_noise X T N), info, avg_map]
  simp only [cost,avg_sub,avg_const,conv_comm N,avg_prod,Function.comp_apply]

theorem info_joint (N : Law G) (X : ω → G) (T : ω → τ) :
    p.info N X T = (p.map (T ⊗ᵥ X)).info N Prod.snd Prod.fst := by
  rw [info_cond,info_cond]
  have e : ((p.map (T ⊗ᵥ X)).prod N).map (observe Prod.snd ⊗ᵥ (Prod.fst ∘ Prod.fst)) =
      (p.prod N).map (observe X ⊗ᵥ (T ∘ Prod.fst)) := by
    apply avg_ext
    intro f
    simp [pair,observe]
  have d : ((p.map (T ⊗ᵥ X)).prod N).map (Prod.fst ∘ Prod.fst) =
      (p.prod N).map (T ∘ Prod.fst) := by
    apply avg_ext
    intro f
    simp [pair]
  unfold cond ent
  rw [e,d]

theorem info_kernel (N : Law G) (X : ω → G) (T : ω → τ) (k : τ → Law G)
    (h : p.kernel X T k) : p.info N X T = p.avg (fun i => N.cost (k (T i))) := by
  have e : (p.prod N).kernel (observe X) (T ∘ Prod.fst) (fun t => (k t).conv N) := by
    rw [kernel_iff] at *
    intro f
    simpa only [avg_prod,avg_conv,avg_const,Function.comp_apply,observe] using
      h (fun t x => N.avg fun n => f t (x+n))
  rw [info_cond,cond_kernel _ _ _ _ e,avg_prod]
  simp only [avg_const,Function.comp_apply,cost,avg_sub,conv_comm N]

end Law
end Cyclic

end

/-! ## 13. Entropy of a mixture of finite channels -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

def experiment (p : Law ω) (T : ω → τ) (m : ω → Law α) : Law (α × τ) :=
  p.bind fun i => (m i).map (fun a => (a,T i))

def kH (p : Law ω) (T : ω → τ) (m : ω → Law α) :=
  (p.experiment T m).H - p.ent T

def kI (p : Law ω) (T : ω → τ) (m : ω → Law α) :=
  p.kH T m - p.avg (fun i => (m i).H)

def together (m : ω → Law α) (k : ω → Law β) (i : ω) := (m i).prod (k i)

infixr:51 " ⋈ᵏ " => together

variable (p : Law ω) (T : ω → τ) (m : ω → Law α)

@[simp] theorem avg_experiment (f : α × τ → ℝ) :
    (p.experiment T m).avg f = p.avg (fun i => (m i).avg fun a => f (a,T i)) := by
  simp [experiment]

@[simp] theorem experiment_snd : (p.experiment T m).map Prod.snd = p.map T := by
  apply avg_ext
  intro f
  simp

theorem exp_joint {q : Law σ} {A : σ → α} {Z : σ → τ}
    (h : q.map (A ⊗ᵥ Z) = p.experiment T m) :
    q.map Z = p.map T := by
  have e := congrArg (fun w => w.map Prod.snd) h
  simp only [map_map,experiment_snd,pair] at e
  exact e

theorem kH_eq {q : Law σ} {A : σ → α} {Z : σ → τ}
    (h : q.map (A ⊗ᵥ Z) = p.experiment T m) :
    q.cond A Z = p.kH T m := by
  unfold kH ent cond
  unfold ent
  rw [h,p.exp_joint T m h]

theorem kH_extend : p.kH T m = (p.extend m).cond Prod.snd (T ∘ Prod.fst) := by
  symm
  apply kH_eq
  apply avg_ext
  intro f
  simp [pair]

theorem kI_eq : p.kI T m = (p.extend m).CMI Prod.snd Prod.fst (T ∘ Prod.fst) := by
  have h : (p.extend m).cond Prod.snd (Prod.fst ⊗ᵥ (T ∘ Prod.fst)) =
      p.avg (fun i => (m i).H) := by
    have hh := p.cond_extend (m ∘ Prod.fst) ((fun i => i) ⊗ᵥ T)
    exact hh
  rw [kI,kH_extend,CMI_as_drop,h]

theorem kI_nonneg : 0 ≤ p.kI T m := by
  rw [kI_eq]
  exact CMI_nonneg _ _ _ _

theorem kI_mono (k : ω → Law β) :
    p.kI T k ≤ p.kI T (m ⋈ᵏ k) := by
  let w := p.extend (m ⋈ᵏ k)
  let f := fun a : ω × α × β => (a.1,a.2.2)
  have he : w.map f = p.extend k := by
    apply avg_ext
    intro g
    simp [w,f,together]
  rw [kI_eq,kI_eq,← he,CMI_map]
  apply CMI_coarsen
  · exact fun _ _ e => congrArg (@Prod.snd α β) e
  · exact fun _ _ e => e

theorem kH_lower (k : ω → Law β) :
    p.avg (fun i => (m i).H) ≤ p.kH T (m ⋈ᵏ k) - p.kH T k := by
  have h := p.kI_mono T m k
  simp only [kI,together,prod_H,avg_add] at h
  linarith only [h]

theorem kH_gain (k : ω → Law β) :
    p.kH T (m ⋈ᵏ k) - p.kH T k ≤ p.kH T m := by
  let q := p.extend (m ⋈ᵏ k)
  let x := fun a : ω × α × β => a.2.1
  let y := fun a : ω × α × β => a.2.2
  let t := T ∘ (@Prod.fst ω (α × β))
  have hx : q.map (x ⊗ᵥ t) = p.experiment T m := by
    apply avg_ext
    intro f
    simp [x,t,pair,q,together]
  have hy : q.map (y ⊗ᵥ t) = p.experiment T k := by
    apply avg_ext
    intro f
    simp [y,t,pair,q,together]
  have h := q.cond_subadd x y t
  rw [p.kH_eq T m hx,p.kH_eq T k hy] at h
  rw [sub_le_iff_le_add, kH_extend p T (m ⋈ᵏ k)]
  exact h

theorem kI_gain (k : ω → Law β) :
    p.kI T (m ⋈ᵏ k) ≤ p.kI T k + p.kI T m := by
  have h := p.kH_gain T m k
  simp only [kI,together,prod_H,avg_add]
  linarith only [h]

end Law
end Cyclic

end

/-! ## 14. Selecting an auxiliary observation by entropy decrease -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

variable (p : Law ω) (T : ω → τ) (m : ω → Law α)

def residual (u : ω → Law β) : ℝ := p.kH T (m ⋈ᵏ u) - p.kH T u

def drop (u : ω → Law β) : ℝ := p.residual T m u - p.residual T m (m ⋈ᵏ u)

theorem training (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : p.kI T m ≤ b) :
    ∃ (σ : Type) (_ : Fintype σ) (u : ω → Law σ),
      p.kI T u ≤ (n:ℝ)*b ∧ p.drop T m u ≤ b/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb0 := (p.kI_nonneg T m).trans hb
  by_contra h
  have bad {σ : Type} [Fintype σ] (u : ω → Law σ)
      (hu : p.kI T u ≤ (n:ℝ)*b) : b/n < p.drop T m u := by
    by_contra! hh
    exact h ⟨σ,inferInstance,u,hu,hh⟩
  have iter (j : ℕ) (hj : j ≤ n) :
      ∃ (σ : Type) (_ : Fintype σ) (u : ω → Law σ),
        p.kI T u ≤ ((j:ℝ)+1)*b ∧
        p.residual T m u ≤ p.kH T m - (j:ℝ)*(b/n) ∧
        (0 < j → p.residual T m u < p.kH T m - (j:ℝ)*(b/n)) := by
    induction j with
    | zero =>
      refine ⟨α,inferInstance,m,by simpa using hb,?_,by simp⟩
      simpa only [Nat.cast_zero,zero_mul,sub_zero,residual] using p.kH_gain T m m
    | succ j ih =>
      obtain ⟨δ,inst,u,hu,hu',_⟩ := ih (Nat.le_of_succ_le hj)
      have hle : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      have hg := bad u (hu.trans (mul_le_mul_of_nonneg_right hle hb0))
      unfold drop at hg
      have hdec : p.residual T m (m ⋈ᵏ u) < p.kH T m - ((j+1:ℕ):ℝ)*(b/n) := by
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith only [hu',hg]
      refine ⟨α × δ,inferInstance,m ⋈ᵏ u,?_,hdec.le,fun _ => hdec⟩
      rw [Nat.cast_add,Nat.cast_one,add_mul _ 1,one_mul]
      exact (p.kI_gain T m u).trans (add_le_add hu hb)
  obtain ⟨δ,inst,u,_,_,hd⟩ := iter n le_rfl
  have h1 := hd hn
  rw [mul_div_cancel₀ _ hp.ne'] at h1
  have h2 := p.kH_lower T m u
  unfold residual at h1
  unfold kI at hb
  linarith only [h1,h2,hb]

variable {Ω : Type} [Fintype Ω]

theorem exp_transform (u : ω → Law β) (q : Law Ω) (X : Ω → β) (Z : Ω → τ)
    (h : q.map (X ⊗ᵥ Z) = p.experiment T u) (f : β → γ) :
    q.map ((f ∘ X) ⊗ᵥ Z) = p.experiment T (fun i => (u i).map f) := by
  apply avg_ext
  intro g
  have hh := congrArg (fun l => l.avg (fun z => g (f z.1,z.2))) h
  simpa only [avg_map,avg_experiment,pair,Function.comp_apply] using hh

theorem exp_extract (u : ω → Law β) (q : Law Ω) (X : Ω → β) (Z : Ω → τ)
    (h : q.map (X ⊗ᵥ Z) = p.experiment T u) (f : β → γ) (k : ω → Law γ)
    (e : ∀ i, (u i).map f = k i) : q.cond (f ∘ X) Z = p.kH T k := by
  apply kH_eq
  rw [p.exp_transform T u q X Z h f,funext e]

theorem training_drop (u : ω → Law β) (q : Law Ω) (A B : Ω → α)
    (U : Ω → β) (Z : Ω → τ)
    (h : q.map ((A ⊗ᵥ B ⊗ᵥ U) ⊗ᵥ Z) = p.experiment T (m ⋈ᵏ m ⋈ᵏ u)) :
    q.CMI A B (U ⊗ᵥ Z) = p.drop T m u := by
  have hu : q.cond U Z = p.kH T u :=
    p.exp_extract T _ q _ _ h (fun i => i.2.2) u (by
      intro i; apply avg_ext; intro f; simp [together])
  have hau : q.cond (A ⊗ᵥ U) Z = p.kH T (m ⋈ᵏ u) :=
    p.exp_extract T _ q _ _ h (fun i => (i.1,i.2.2)) (m ⋈ᵏ u) (by
      intro i; apply avg_ext; intro f; simp [together])
  have hbu : q.cond (B ⊗ᵥ U) Z = p.kH T (m ⋈ᵏ u) :=
    p.exp_extract T _ q _ _ h Prod.snd (m ⋈ᵏ u) (by
      intro i; apply avg_ext; intro f; simp [together])
  have habu := p.kH_eq T _ h
  rw [cond_pair_chain] at hau hbu
  rw [cond_pair_chain,cond_pair_chain] at habu
  have e : q.cond A (B ⊗ᵥ U ⊗ᵥ Z) = q.cond A ((B ⊗ᵥ U) ⊗ᵥ Z) := by
    apply q.cond_ext (fun _ _ => Iff.rfl)
    simp [pair,and_assoc]
  rw [CMI_as_drop,e]
  unfold drop residual
  linarith only [hu,hau,hbu,habu]

theorem training_information (u : ω → Law β) (q : Law Ω) (U : Ω → β)
    (E : Ω → γ) (Z : Ω → τ) (e : ω → γ)
    (h : q.map (U ⊗ᵥ E ⊗ᵥ Z) = p.experiment (e ⊗ᵥ T) u) :
    q.CMI E U Z ≤ p.kI T u := by
  have h1 : q.map (U ⊗ᵥ Z) = p.experiment T u := by
    apply avg_ext
    intro f
    have hh := congrArg (fun l => l.avg (fun a => f (a.1,a.2.2))) h
    simpa only [avg_map,pair,avg_experiment] using hh
  rw [CMI_swap,CMI_as_drop,p.kH_eq T u h1,p.kH_eq (e ⊗ᵥ T) u h]
  exact sub_le_sub_left (sub_nonneg.mp (p.kI_nonneg (e ⊗ᵥ T) u)) _

end Law
end Cyclic

end

/-! ## 15. Uniform measures on finite subgroups -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]

variable {G : Type} [Fintype G] [AddCommGroup G]

def supportSet (U : AddSubgroup G) : Finset G := univ.filter (fun x => x ∈ U)

theorem support_nonempty (U : AddSubgroup G) : (supportSet U).Nonempty :=
  ⟨0,by simp [supportSet]⟩

def haar (U : AddSubgroup G) : Law G where
  mass x := if x ∈ U then ((supportSet U).card : ℝ)⁻¹ else 0
  nn x := by split <;> positivity
  total := by
    rw [← Finset.sum_filter]
    change (∑ _ ∈ supportSet U, ((supportSet U).card : ℝ)⁻¹) = _
    have h : 0 < ((supportSet U).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (support_nonempty U)
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ h.ne']

variable (U V : AddSubgroup G)

theorem haar_pos {x : G} : 0 < (haar U).mass x ↔ x ∈ U := by
  have h : 0 < ((supportSet U).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (support_nonempty U)
  change 0 < (if x ∈ U then ((supportSet U).card : ℝ)⁻¹ else 0) ↔ _
  split <;> simp_all

theorem haar_shift {a : G} (h : a ∈ U) (f : G → ℝ) :
    (haar U).avg (fun x => f (a+x)) = (haar U).avg f := by
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro x
  change (haar U).mass x * f (a+x) = (haar U).mass (a+x) * f (a+x)
  simp [haar,U.add_mem_cancel_left h]

theorem haar_reflect {a : G} (h : a ∈ U) (f : G → ℝ) :
    (haar U).avg (fun x => f (a-x)) = (haar U).avg f := by
  apply Fintype.sum_equiv (Equiv.subLeft a)
  intro x
  change (haar U).mass x * f (a-x) = (haar U).mass (a-x) * f (a-x)
  simp [haar,sub_eq_add_neg,U.add_mem_cancel_left h]

theorem haar_opp : (haar U).opp = haar U := by
  apply avg_ext
  intro f
  simpa only [avg_opp,zero_sub] using haar_reflect U U.zero_mem f

theorem haar_conv_shift {a : G} (h : a ∈ U ⊔ V) (f : G → ℝ) :
    ((haar U).conv (haar V)).avg (fun x => f (a+x)) =
       ((haar U).conv (haar V)).avg f := by
  obtain ⟨u,hu,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [avg_conv,avg_conv,← haar_shift U hu (fun x => (haar V).avg (fun y => f (x+y)))]
  apply avg_congr
  intro x _
  rw [← haar_shift V hv (fun y => f (u+x+y))]
  apply avg_congr
  intro y _
  congr 1
  abel

theorem haar_conv : (haar U).conv (haar V) = haar (U ⊔ V) := by
  apply avg_ext
  intro f
  let r := (haar U).conv (haar V)
  let l := haar (U ⊔ V)
  calc
    _ = l.avg (fun a => r.avg (fun x => f (a+x))) := by
      symm
      calc
        _ = l.avg (fun _ => r.avg f) := by
          apply avg_congr
          intro a ha
          exact haar_conv_shift U V ((haar_pos _).mp ha) f
        _ = _ := avg_const l _
    _ = _ := by
      rw [avg_swap]
      dsimp only [r]
      rw [avg_conv]
      calc
        _ = (haar U).avg (fun _ => (haar V).avg (fun _ => l.avg f)) := by
          apply avg_congr
          intro x hx
          apply avg_congr
          intro y hy
          have hxy : x+y ∈ U ⊔ V := AddSubgroup.mem_sup.mpr
            ⟨x,(haar_pos _).mp hx,y,(haar_pos _).mp hy,rfl⟩
          simpa only [add_comm] using haar_shift (U ⊔ V) hxy f
        _ = _ := by simp [l]

theorem haar_dif : (haar U).dif (haar V) = haar (U ⊔ V) := by
  rw [dif,haar_opp,haar_conv]

theorem haar_split (f : G → G → ℝ) :
    (haar U).avg (fun s => (haar U).avg fun x => f x (s-x)) =
      (haar U).avg (fun x => (haar U).avg fun y => f x y) := by
  rw [avg_swap]
  apply avg_congr
  intro x hx
  simpa only [sub_eq_add_neg,add_comm] using
    haar_shift U (U.neg_mem ((haar_pos _).mp hx)) (f x)

end Law
end Cyclic

end

/-! ## 16. Conditioning a kernel and adjoining independent experiments -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ σ τ δ ε : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ] [Fintype δ] [Fintype ε]

variable (p : Law ω)

theorem avg_fibre (T : ω → τ) (t : τ) (f : ω → ℝ) :
    (p.map T).mass t * (p.post T t).avg f = p.avg (fun i => if T i = t then f i else 0) := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,post_mul]
  by_cases he : T i = t <;> simp [he]

theorem kernel_fibre (X : ω → α) (Y : ω → β) (T : ω → τ) (k : β → Law α)
    (h : p.kernel X (Y ⊗ᵥ T) (k ∘ Prod.fst)) (t : τ) :
    (p.post T t).kernel X Y k := by
  by_cases ht : 0 < (p.map T).mass t
  · rw [kernel_iff] at *
    intro f
    apply mul_left_cancel₀ ht.ne'
    rw [avg_fibre,avg_fibre]
    have e := h (fun y a => if y.2 = t then f y.1 a else 0)
    refine e.trans ?_
    apply avg_congr
    intro i _
    simp only [pair,Function.comp_apply]
    by_cases eh : T i = t <;> simp [eh]
  · rw [post,dif_neg ht]
    exact p.kernel_forget _ _ _ h Prod.fst k (fun _ _ => rfl)

theorem kernel_parallel (l : ω → Law α) (r : ω → Law β)
    (X : α → γ) (Y : α → σ) (k : σ → Law γ)
    (W : β → δ) (V : β → ε) (d : ε → Law δ)
    (T : ω → τ)
    (hl : ∀ i, (l i).kernel X Y k) (hr : ∀ i, (r i).kernel W V d) :
    (p.parallel l r).kernel ((X ∘ left) ⊗ᵥ (W ∘ right))
      (((Y ∘ left) ⊗ᵥ (V ∘ right)) ⊗ᵥ (T ∘ base))
      (fun y => (k y.1.1).prod (d y.1.2)) := by
  rw [kernel_iff]
  intro f
  simp only [avg_parallel,pair,left,right,base,Function.comp_apply,avg_prod]
  apply avg_congr
  intro i _
  have hl' := ((l i).kernel_iff X Y k).mp (hl i)
  have hr' := ((r i).kernel_iff W V d).mp (hr i)
  calc
    _ = (l i).avg (fun a => (r i).avg (fun b =>
        (d (V b)).avg (fun w => f ((Y a,V b),T i) (X a,w)))) := by
      apply avg_congr
      intro a _
      exact hr' (fun v w => f ((Y a,v),T i) (X a,w))
    _ = _ := by
      rw [avg_swap (l i) (r i), avg_swap (l i) (r i)]
      apply avg_congr
      intro b _
      exact hl' (fun y x => (d (V b)).avg (fun w => f ((y,V b),T i) (x,w)))

theorem map_sub_support {X : ω → α} {Y : ω → β} {q : Law γ}
    {A : γ → α} {B : γ → β} (h : p.map (X ⊗ᵥ Y) = q.map (A ⊗ᵥ B)) :
    p.map X = q.map A ∧ p.map Y = q.map B := by
  constructor
  · have a := congrArg (fun l => l.map Prod.fst) h
    simpa only [map_map,pair] using a
  · have a := congrArg (fun l => l.map Prod.snd) h
    simpa only [map_map,pair] using a

theorem CKL_joint (X : ω → α) (T : ω → τ) (r : Law α) :
    p.CKL X T r = (p.map (X ⊗ᵥ T)).CKL Prod.fst Prod.snd r := by
  rw [CKL_map]
  rfl

theorem dominated_joint (X : ω → α) (r : Law α) (q : Law γ) (Y : γ → α)
    (h : p.map X = q.map Y) (hd : p.dominated X r) : q.dominated Y r := by
  intro i hi
  have h1 := q.mass_map_pos Y hi
  rw [← h,mass_map] at h1
  by_contra hnot
  apply (not_lt.mpr (le_of_eq ?_)) h1
  apply sum_eq_zero
  intro j _
  split
  next he =>
    rcases (p.nn j).eq_or_lt with h0|h0
    · exact h0.symm
    · exact (hnot (he ▸ hd j h0)).elim
  next => rfl

end Law
end Cyclic

end

/-! ## 17. The marginal experiment with one latent label -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

abbrev Side (ω G σ : Type) := ω × G × G × G × G × σ

namespace Side

def origin (a : Side ω G σ) : ω := a.1
def total (a : Side ω G σ) : G := a.2.1
def first (a : Side ω G σ) : G := a.2.2.1
def second (a : Side ω G σ) : G := total a - first a
def noiseA (a : Side ω G σ) : G := a.2.2.2.1
def noiseB (a : Side ω G σ) : G := a.2.2.2.2.1
def tape (a : Side ω G σ) : σ := a.2.2.2.2.2
def recA (a : Side ω G σ) : G := first a + noiseA a
def recB (a : Side ω G σ) : G := second a + noiseB a

omit [Fintype ω] [Fintype σ] [Fintype G] in
theorem sum (a : Side ω G σ) : first a + second a = total a := by
  rw [second,add_sub_cancel]

end Side

open Side

def side (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ) :
    Law (Side ω G σ) :=
  p.extend fun i => (haar (V i)).prod
    ((haar (V i)).prod (N.prod (N.prod (u i))))

variable (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)

@[simp] theorem avg_side (f : Side ω G σ → ℝ) :
    (p.side V N u).avg f =
      p.avg (fun i => (haar (V i)).avg fun s => (haar (V i)).avg fun x =>
        N.avg fun n => N.avg fun m => (u i).avg fun z => f (i,s,x,n,m,z)) := by
  simp [side]

theorem side_total (T : ω → τ) :
    (p.side V N u).map (Side.total ⊗ᵥ (T ∘ origin)) = p.experiment T (haar ∘ V) := by
  apply avg_ext
  intro f
  simp [pair,Side.total,origin]

theorem side_tape (T : ω → τ) :
    (p.side V N u).map (tape ⊗ᵥ (T ∘ origin)) = p.experiment T u := by
  apply avg_ext
  intro f
  simp [pair,tape,origin]

theorem side_noise :
    (p.side V N u).map noiseA = N ∧ (p.side V N u).map noiseB = N := by
  constructor <;> apply avg_ext <;> intro f <;> simp [noiseA,noiseB]

def noisy (V : ω → AddSubgroup G) (N : Law G) (i : ω) := (haar (V i)).conv N

theorem side_data (T : ω → τ) :
    (p.side V N u).map ((recA ⊗ᵥ recB ⊗ᵥ tape) ⊗ᵥ (T ∘ origin)) =
      p.experiment T (noisy V N ⋈ᵏ noisy V N ⋈ᵏ u) := by
  apply avg_ext
  intro f
  simp only [avg_map,avg_side,recA,recB,first,second,Side.total,noiseA,noiseB,tape,
    origin,pair,Function.comp_apply,avg_experiment,together,avg_prod,noisy,avg_conv]
  apply avg_congr
  intro i _
  rw [haar_split (V i) (fun x y => N.avg fun n => N.avg fun m => (u i).avg
    fun z => f ((x+n,y+m,z),T i))]
  apply avg_congr
  intro x _
  rw [avg_swap (haar (V i)) N]

theorem side_uniform (T : ω → τ) :
    (p.side V N u).kernel first
      ((origin ⊗ᵥ tape) ⊗ᵥ Side.total ⊗ᵥ (T ∘ origin))
      ((fun a : ω × σ => haar (V a.1)) ∘ Prod.fst) ∧
    (p.side V N u).kernel second
      ((origin ⊗ᵥ tape) ⊗ᵥ Side.total ⊗ᵥ (T ∘ origin))
      ((fun a : ω × σ => haar (V a.1)) ∘ Prod.fst) := by
  constructor
  · rw [kernel_iff]
    intro f
    simp only [avg_side,pair,first,tape,origin,Side.total,Function.comp_apply,avg_const]
    apply avg_congr
    intro i _
    apply avg_congr
    intro s _
    rw [avg_swap (haar (V i)) (u i)]
  · rw [kernel_iff]
    intro f
    simp only [avg_side,pair,first,second,tape,origin,Side.total,Function.comp_apply,avg_const]
    apply avg_congr
    intro i _
    apply avg_congr
    intro s hs
    rw [haar_reflect (V i) ((haar_pos _).mp hs)
      (fun y => (u i).avg fun z => f ((i,z),s,T i) y)]
    rw [avg_swap (haar (V i)) (u i)]

def models (p : Law ω) (T : ω → τ) (S : ω → G) (V : ω → AddSubgroup G) :=
  p.map (S ⊗ᵥ T) = p.experiment T (haar ∘ V)

theorem models_info (T : ω → τ) (S : ω → G) (h : p.models T S V) :
    p.info N S T = p.kH T (noisy V N) - N.H := by
  rw [info_cond]
  have e : (p.prod N).map (observe S ⊗ᵥ (T ∘ Prod.fst)) = p.experiment T (noisy V N) := by
    apply avg_ext
    intro f
    have hh := congrArg (fun l => l.avg (fun z => N.avg fun n => f (z.1+n,z.2))) h
    simpa only [avg_map,pair,avg_experiment,avg_prod,observe,noisy,avg_conv,
      Function.comp_apply] using hh
  rw [p.kH_eq T _ e]

theorem models_kI (T : ω → τ) (S : ω → G) (h : p.models T S V) :
    p.kI T (noisy V N) ≤ p.info N S T := by
  rw [models_info p V N T S h,kI]
  apply sub_le_sub_left
  apply le_avg
  intro i _
  rw [noisy,conv_comm]
  exact sub_nonneg.mp (N.cost_nonneg (haar (V i)))

theorem models_cost (T : ω → τ) (S : ω → G) (h : p.models T S V) :
    p.avg (fun i => N.cost (haar (V i))) ≤ p.info N S T := by
  rw [models_info p V N T S h]
  simp only [cost,avg_sub,avg_const,conv_comm N]
  exact sub_le_sub (sub_nonneg.mp (p.kI_nonneg T (noisy V N))) le_rfl

theorem models_transport {Ω : Type} [Fintype Ω] (q : Law Ω) (k : Ω → ω)
    (hk : q.map k = p) (Y : Ω → G) (S : ω → G) (T : ω → τ)
    (hs : p.models T S V) (hy : q.map (Y ⊗ᵥ (T ∘ k)) = p.map (S ⊗ᵥ T)) :
    q.models (T ∘ k) Y (V ∘ k) := by
  unfold models at *
  rw [hy,hs]
  conv_lhs => rw [← hk]
  apply avg_ext
  intro f
  simp

end Law
end Cyclic

end

/-! ## 18. Coupling the two experiments through the old points -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {Ω : Type} [Fintype Ω]

theorem posterior_map (p : Law ω) (q : Law Ω) (T : ω → τ) (S : Ω → τ)
    (h : p.map T = q.map S) : p.bind (q.post S ∘ T) = q := by
  have e : p.bind (q.post S ∘ T) = (p.map T).bind (q.post S) := by
    apply avg_ext
    intro f
    simp
  rw [e,h,bind_post]

theorem posterior_good (p : Law ω) (q : Law Ω) (T : ω → τ) (S : Ω → τ)
    (h : p.map T = q.map S) {i : ω} {z : Ω} (hi : 0 < p.mass i)
    (hz : 0 < (q.post S (T i)).mass z) : S z = T i := by
  have hp := p.mass_map_pos T hi
  rw [h] at hp
  exact (q.post_support S hp hz).1

open Side

def request (T : ω → τ) : Side ω G σ → G × τ := Side.total ⊗ᵥ (T ∘ origin)

def prepare (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) := (p.side V N u).post (request T)

abbrev Both (ω G σ : Type) := (ω × Side ω G σ) × Side ω G σ

def twoSides (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G) : Law (Both ω G σ) :=
  p.parallel (p.prepare V N u T ∘ (S ⊗ᵥ T)) (p.prepare V N u T ∘ (Sp ⊗ᵥ T))

structure Valid (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S : ω → G) (q : Law Ω) (o : Ω → ω) (L : Ω → Side ω G σ) : Prop where
  distrib : q.map L = p.side V N u
  matchReq : ∀ i, 0 < q.mass i → request T (L i) = (S (o i), T (o i))

variable (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G)

theorem two_valid (h : p.models T S V) (hp : p.models T Sp V) :
    let q := p.twoSides V N u T S Sp
    p.Valid V N u T S q base left ∧ p.Valid V N u T Sp q base right := by
  let q := p.twoSides V N u T S Sp
  let B := p.side V N u
  let l := p.prepare V N u T ∘ (S ⊗ᵥ T)
  let r := p.prepare V N u T ∘ (Sp ⊗ᵥ T)
  have hl : p.map (S ⊗ᵥ T) = B.map (request T) := h.trans (p.side_total V N u T).symm
  have hr : p.map (Sp ⊗ᵥ T) = B.map (request T) := hp.trans (p.side_total V N u T).symm
  constructor
  · constructor
    · have e : q.map left = p.bind l := by
        apply avg_ext
        intro f
        simp [q,twoSides,l,left]
      exact e.trans (posterior_map p B _ _ hl)
    · intro i hi
      obtain ⟨hi',hli,_⟩ := p.parallel_pos l r hi
      exact posterior_good p B _ _ hl hi' hli
  · constructor
    · have e : q.map right = p.bind r := by
        apply avg_ext
        intro f
        simp [q,twoSides,r,right]
      exact e.trans (posterior_map p B _ _ hr)
    · intro i hi
      obtain ⟨hi',_,hri⟩ := p.parallel_pos l r hi
      exact posterior_good p B _ _ hr hi' hri

theorem two_base : (p.twoSides V N u T S Sp).map base = p :=
  p.parallel_base _ _

theorem two_info : (p.twoSides V N u T S Sp).CMI left right (T ∘ base)
    ≤ p.CMI S Sp T := p.CMI_parallel _ _ _ _ _

variable {p V N u T S} {q : Law Ω} {o : Ω → ω} {L : Ω → Side ω G σ}

omit [Fintype τ] in
theorem Valid.time (h : p.Valid V N u T S q o L) (i : Ω) (hi : 0 < q.mass i) :
    T (origin (L i)) = T (o i) := congrArg Prod.snd (h.matchReq i hi)

omit [Fintype τ] in
theorem Valid.total (h : p.Valid V N u T S q o L) (i : Ω) (hi : 0 < q.mass i) :
    Side.total (L i) = S (o i) := congrArg Prod.fst (h.matchReq i hi)

omit [Fintype τ] in
theorem Valid.origin_map (h : p.Valid V N u T S q o L) :
    q.map (origin ∘ L) = p := by
  rw [map_comp,h.distrib]
  exact p.extend_fst _

theorem Valid.label_map (h : p.Valid V N u T S q o L) (E : ω → ι) :
    q.map ((E ∘ origin ∘ L) ⊗ᵥ (T ∘ o)) = p.map (E ⊗ᵥ T) := by
  calc
    _ = q.map ((E ⊗ᵥ T) ∘ origin ∘ L) := by
      apply map_congr
      intro i hi
      simp [pair,h.time i hi]
    _ = _ := by rw [map_comp _ (origin ∘ L) (E ⊗ᵥ T),h.origin_map]

omit [Fintype τ] in
theorem Valid.noises (h : p.Valid V N u T S q o L) :
    q.map (noiseA ∘ L) = N ∧ q.map (noiseB ∘ L) = N := by
  rw [map_comp,map_comp,h.distrib]
  exact p.side_noise V N u

theorem Valid.training (h : p.Valid V N u T S q o L) :
    q.CMI (recA ∘ L) (recB ∘ L) ((tape ∘ L) ⊗ᵥ (T ∘ o)) = p.drop T (noisy V N) u := by
  apply training_drop
  calc
    _ = q.map (((recA ⊗ᵥ recB ⊗ᵥ tape) ⊗ᵥ (T ∘ origin)) ∘ L) := by
      apply map_congr
      intro i hi
      simp [pair,h.time i hi]
    _ = _ := by rw [map_comp,h.distrib,side_data]

theorem Valid.tape_info (h : p.Valid V N u T S q o L) (E : ω → ι) :
    q.CMI (E ∘ origin ∘ L) (tape ∘ L) (T ∘ o) ≤ p.kI T u := by
  apply training_information _ _ _ _ _ _ _ E
  calc
    _ = q.map ((tape ⊗ᵥ ((E ⊗ᵥ T) ∘ origin)) ∘ L) := by
      apply map_congr
      intro i hi
      simp [pair,h.time i hi]
    _ = _ := by rw [map_comp,h.distrib,side_tape]

theorem Valid.CKL (h : p.Valid V N u T S q o L) (E : ω → ι) (r : Law ι) :
    q.CKL (E ∘ origin ∘ L) (T ∘ o) r = p.CKL E T r := by
  rw [CKL_joint,h.label_map,← CKL_joint]

omit [Fintype τ] in
theorem Valid.dominated (h : p.Valid V N u T S q o L) (E : ω → ι) (r : Law ι)
    (he : p.dominated E r) : q.dominated (E ∘ origin ∘ L) r := by
  apply p.dominated_joint E r _ _ _ he
  rw [map_comp,h.origin_map]

end Law
end Cyclic

end

/-! ## 19. Uniformity of the two new points in the sum subgroup -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

open Side

theorem models_of_kernel (p : Law ω) (X : ω → G) (T : ω → τ)
    (k : τ → AddSubgroup G) (h : p.kernel X T (haar ∘ k)) (S : τ → σ) :
    p.models (S ∘ T) X (k ∘ T) := by
  rw [kernel_iff] at h
  apply avg_ext
  intro f
  rw [avg_map,avg_experiment]
  exact h (fun t x => f (x,S t))

theorem haar_sub_map (U V : AddSubgroup G) :
    ((haar U).prod (haar V)).map (fun a => a.1 - a.2) = haar (U ⊔ V) := by
  rw [← haar_dif]
  apply avg_ext
  intro f
  simp

theorem haar_rsub_map (U V : AddSubgroup G) :
    ((haar U).prod (haar V)).map (fun a => a.2 - a.1) = haar (U ⊔ V) := by
  rw [sup_comm,← haar_dif]
  apply avg_ext
  intro f
  simp only [avg_map,avg_prod,avg_dif]
  rw [avg_swap]

def newT (T : ω → τ) : Both ω G σ → (σ × σ) × τ :=
  ((tape ∘ left) ⊗ᵥ (tape ∘ right)) ⊗ᵥ (T ∘ base)

def newE (E : ω → ι) : Both ω G σ → ι × ι :=
  (E ∘ origin ∘ left) ⊗ᵥ (E ∘ origin ∘ right)

def newV (V : ω → AddSubgroup G) (i : Both ω G σ) : AddSubgroup G :=
  V (origin (left i)) ⊔ V (origin (right i))

def D (i : Both ω G σ) : G := first (left i) - first (right i)
def Dp (i : Both ω G σ) : G := second (right i) - second (left i)

variable (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G)

theorem two_models :
    let q := p.twoSides V N u T S Sp
    q.models (newT T) D (newV V) ∧ q.models (newT T) Dp (newV V) := by
  let K := fun a : ω × σ => haar (V a.1)
  let P := p.prepare V N u T
  let obs : Side ω G σ → ω × σ := origin ⊗ᵥ tape
  let q := p.twoSides V N u T S Sp
  let F := ((obs ∘ left) ⊗ᵥ (obs ∘ right)) ⊗ᵥ (T ∘ (@base ω (Side ω G σ) (Side ω G σ)))
  let H := fun z : ((ω × σ) × (ω × σ)) × τ => V z.1.1.1 ⊔ V z.1.2.1
  let t := fun z : ((ω × σ) × (ω × σ)) × τ => ((z.1.1.2,z.1.2.2),z.2)
  have h1 (c : G × τ) : (P c).kernel first obs K :=
    (p.side V N u).kernel_fibre first obs (request T) K (p.side_uniform V N u T).1 c
  have h2 (c : G × τ) : (P c).kernel second obs K :=
    (p.side V N u).kernel_fibre second obs (request T) K (p.side_uniform V N u T).2 c
  let l := P ∘ (S ⊗ᵥ T)
  let r := P ∘ (Sp ⊗ᵥ T)
  have hl := p.kernel_parallel l r first obs K first obs K T
    (fun _ => h1 _) (fun _ => h1 _)
  have hr := p.kernel_parallel l r second obs K second obs K T
    (fun _ => h2 _) (fun _ => h2 _)
  have hD : q.kernel D F (haar ∘ H) := by
    have h := (p.parallel l r).kernel_comp _ _ _ hl (fun a => a.1-a.2)
    simp only [K,haar_sub_map] at h
    exact h
  have hDp : q.kernel Dp F (haar ∘ H) := by
    have h := (p.parallel l r).kernel_comp _ _ _ hr (fun a => a.2-a.1)
    simp only [K,haar_rsub_map] at h
    exact h
  exact ⟨q.models_of_kernel D F H hD t,q.models_of_kernel Dp F H hDp t⟩

end Law
end Cyclic

end

/-! ## 20. One step of the construction -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

open Side

def updated (q : Law (Both ω G σ)) (T : ω → τ) :=
  q.recouple (recA ∘ left) (recB ∘ left) (tape ∘ left)
    (recA ∘ right) (recB ∘ right) (tape ∘ right) (T ∘ base)

variable (p : Law ω) (V : ω → AddSubgroup G) (N : Law G) (u : ω → Law σ)
  (T : ω → τ) (S Sp : ω → G)

theorem updated_models :
    let w := (p.twoSides V N u T S Sp).updated T
    w.models (newT T ∘ base) (D ∘ left) (newV V ∘ base) ∧
    w.models (newT T ∘ base) (Dp ∘ right) (newV V ∘ base) := by
  let q := p.twoSides V N u T S Sp
  let t : Both ω G σ → _ := newT T
  let a := ((recA ∘ left) ⊗ᵥ (recA ∘ right)) ⊗ᵥ t
  let b := ((recB ∘ left) ⊗ᵥ (recB ∘ right)) ⊗ᵥ t
  obtain ⟨hl,hr⟩ := p.two_models V N u T S Sp
  have e := q.redraw_base a b
  exact ⟨q.models_transport (newV V) _ _ e _ _ _ hl
            (q.redraw_joint_left a b t D (fun _ _ h => congrArg Prod.snd h)),
         q.models_transport (newV V) _ _ e _ _ _ hr
            (q.redraw_joint_right a b t Dp (fun _ _ h => congrArg Prod.snd h))⟩

theorem updated_error (h : p.models T S V) (hp : p.models T Sp V)
    (Z : Law G) (b : ℝ) (hz : Z.opp = Z) (ha : Z.Affordable N b) :
    let w := (p.twoSides V N u T S Sp).updated T
    w.err Z (D ∘ left) (Dp ∘ right) ≤ p.err Z S Sp + 8*b := by
  let q := p.twoSides V N u T S Sp
  obtain ⟨hl,hr⟩ := p.two_valid V N u T S Sp h hp
  have hb : q.map base = p := p.two_base V N u T S Sp
  have e : q.map (fun i => first (left i) + second (left i) -
      (first (right i) + second (right i))) = p.map (fun i => S i - Sp i) := by
    conv_rhs => rw [← hb]
    rw [map_map]
    apply map_congr
    intro i hi
    rw [Side.sum,Side.sum,hl.total i hi,hr.total i hi]
  have r := q.merge_error ha hz (first ∘ left) (second ∘ left) (first ∘ right)
    (second ∘ right) (noiseA ∘ left) (noiseB ∘ left) (noiseA ∘ right) (noiseB ∘ right)
    (tape ∘ left) (tape ∘ right) (T ∘ base)
    hl.noises.1 hl.noises.2 hr.noises.1 hr.noises.2
  apply le_trans r
  change Z.cost (q.map (fun i => first (left i) + second (left i) -
      (first (right i) + second (right i)))) + 8*b ≤ _
  rw [e]
  exact le_rfl

theorem updated_budget (h : p.models T S V) (hp : p.models T Sp V)
    (E : ω → ι) (r : Law ι) (he : p.dominated E r)
    (j b d c : ℝ) (hj : p.CMI S Sp T ≤ j) (hd : p.CKL E T r ≤ d)
    (hc : p.kI T u ≤ c) (hb : p.drop T (noisy V N) u ≤ b) :
    let w := (p.twoSides V N u T S Sp).updated T
    w.CMI (D ∘ left) (Dp ∘ right) (newT T ∘ base) ≤ j + 2*b ∧
    w.CKL (newE E ∘ base) (newT T ∘ base) (r.prod r) ≤ 2*d + 2*c + j ∧
    w.dominated (newE E ∘ base) (r.prod r) := by
  let q := p.twoSides V N u T S Sp
  obtain ⟨hl,hr⟩ := p.two_valid V N u T S Sp h hp
  have he₁ := hl.dominated E r he
  have he₂ := hr.dominated E r he
  have ht := q.recouple_budget (recA ∘ left) (recB ∘ left) (tape ∘ left)
    (recA ∘ right) (recB ∘ right) (tape ∘ right) (T ∘ base) D Dp
    (E ∘ origin ∘ left) (E ∘ origin ∘ right) r r left right he₁ he₂
    (fun _ _ e => congrArg ((recA ⊗ᵥ recB) ⊗ᵥ (E ∘ origin) ⊗ᵥ tape) e)
    (fun _ _ e => congrArg ((recA ⊗ᵥ recB) ⊗ᵥ (E ∘ origin) ⊗ᵥ tape) e)
    ((p.two_info V N u T S Sp).trans hj)
    (hl.training.le.trans hb) (hr.training.le.trans hb)
    ((hl.CKL E r).le.trans hd) ((hr.CKL E r).le.trans hd)
    ((hl.tape_info E).trans hc) ((hr.tape_info E).trans hc)
  refine ⟨ht.1,ht.2,?_⟩
  apply map_dominated
  rw [updated,recouple,redraw_base]
  exact q.dominated_prod _ _ r r he₁ he₂

end Law
end Cyclic

end

/-! ## 21. The invariant under doubling -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

def feasible (r : Law ι) (U : ι → AddSubgroup G) (Z : Law G) (j d a : ℝ) : Prop :=
  ∃ (Ω T : Type) (_ : Fintype Ω) (_ : Fintype T)
    (p : Law Ω) (E : Ω → ι) (t : Ω → T) (S Sp : Ω → G),
    p.models t S (U ∘ E) ∧ p.models t Sp (U ∘ E) ∧ p.dominated E r ∧
    p.CMI S Sp t ≤ j ∧ p.CKL E t r ≤ d ∧ p.err Z S Sp ≤ a

def combine (U : ι → AddSubgroup G) (x : ι × ι) := U x.1 ⊔ U x.2

variable {r : Law ι} {U : ι → AddSubgroup G} {Z : Law G} {j d a : ℝ}

theorem feasible.mono (hf : r.feasible U Z j d a) {j' d' a' : ℝ}
    (hj : j ≤ j') (hd : d ≤ d') (ha : a ≤ a') : r.feasible U Z j' d' a' := by
  obtain ⟨Ω,T,_,_,p,E,t,S,Sp,h,hp,he,h1,h2,h3⟩ := hf
  exact ⟨Ω,T,inferInstance,inferInstance,p,E,t,S,Sp,h,hp,he,h1.trans hj,h2.trans hd,h3.trans ha⟩

theorem feasible.step (hf : r.feasible U Z j d a)
    (N : Law G) (b c : ℝ) (n : ℕ) (hn : 0 < n) (hz : Z.opp = Z)
    (ha : Z.Affordable N c) (hb : j + a + 2*N.rd Z ≤ b) :
    (r.prod r).feasible (combine U) Z (j + 2*(b/n)) (2*d + 2*(n*b) + j) (a + 8*c) := by
  obtain ⟨ω,τ,_,_,p,E,T,S,Sp,h,hp,he,hj,hd,ha₀⟩ := hf
  let V := U ∘ E
  have h1 : p.info N S T ≤ b := by
    have h2 := p.info_coupled Z S Sp T
    have h3 := p.info_change N Z S T
    linarith only [h2,h3,hj,ha₀,hb]
  obtain ⟨δ,inst,u,hu,hv⟩ :=
    p.training T (noisy V N) n hn b ((p.models_kI V N T S h).trans h1)
  let q := p.twoSides V N u T S Sp
  let w := q.updated T
  obtain ⟨hL,hR⟩ := p.updated_models V N u T S Sp
  obtain ⟨hm,hc,he'⟩ := p.updated_budget V N u T S Sp h hp E r he
    j (b/n) d (n*b) hj hd hu hv
  have hh := p.updated_error V N u T S Sp h hp Z c hz ha
  exact ⟨Redraw (Both ω G δ),(δ × δ) × τ,inferInstance,inferInstance,w,
    newE E ∘ base,newT T ∘ base,D ∘ left,Dp ∘ right,
    hL,hR,he',hm,hc,hh.trans (add_le_add_left ha₀ _)⟩

theorem feasible.mixture (hf : r.feasible U Z j d a) :
    ∃ q : Law ι, q.dominated (fun i => i) r ∧ q.KL r ≤ d ∧
      q.avg (fun i => Z.cost (haar (U i))) ≤ j+a := by
  obtain ⟨ω,τ,_,_,p,E,T,S,Sp,h,_,he,hj,hd,ha⟩ := hf
  refine ⟨p.map E,?_,?_,?_⟩
  · exact p.dominated_joint E r (p.map E) (fun i => i) (map_id _).symm he
  · apply le_trans _ hd
    rw [KL,avg_map,CKL_expand]
    exact sub_le_sub_left (p.cond_le E T) _
  · rw [avg_map]
    exact (p.models_cost _ Z T S h).trans
      ((p.info_coupled Z S Sp T).trans (add_le_add hj ha))

end Law
end Cyclic

end

/-! ## 22. The initial posterior coupling -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (p : Law ω)

theorem cond_unit (X : ω → ι) :
    p.cond X (fun _ => ()) = p.ent X := by
  have h : p.ent (fun _ => ()) = 0 := by
    have e : p.map (fun _ => ()) = pure () := by apply avg_ext; intro f; simp
    rw [ent,e,H,avg_pure]
    simp [pure]
  rw [cond,h,sub_zero]
  apply ent_eq
  simp [pair]

theorem CMI_unit (X : ω → ι) (Y : ω → τ) :
    p.CMI X Y (fun _ => ()) = p.MI X Y := by
  rw [CMI,cond_unit,cond_unit,cond_unit,MI]

theorem CKL_unit (X : ω → ι) : p.CKL X (fun _ => ()) (p.map X) = 0 := by
  rw [CKL_expand,cond_unit,ent_expand,sub_self]

theorem models_unit (X : ω → G) (E : ω → ι) (r : Law ι)
    (U : ι → AddSubgroup G) (he : p.map E = r)
    (hx : p.map X = r.bind (haar ∘ U)) :
    p.models (fun _ => ()) X (U ∘ E) := by
  apply avg_ext
  intro f
  have h := congrArg (fun l => l.avg fun x => f (x,())) hx
  rw [← he] at h
  simpa only [avg_map,avg_bind,Function.comp_apply,avg_experiment,pair] using h

def twin (Y : ω → τ) := p.extend (p.post Y ∘ Y)

theorem twin_draw (Y : ω → τ) : (p.twin Y).map Prod.snd = p := by
  apply avg_ext
  intro f
  simpa only [twin,avg_map,avg_extend,Function.comp_apply] using p.avg_post Y (fun _ => f)

theorem twin_record (Y : ω → τ) {i : ω × ω} (hi : 0 < (p.twin Y).mass i) : Y i.2 = Y i.1 := by
  obtain ⟨x,y⟩ := i
  rw [twin,mass_extend] at hi
  have hx := pos_of_mul_pos_left hi ((p.post Y (Y x)).nn y)
  have hy := pos_of_mul_pos_right hi (p.nn x)
  exact (p.post_support Y (p.mass_map_pos Y hx) hy).1

theorem twin_information (X : ω → ι) (Y : ω → τ) :
    (p.twin Y).MI (X ∘ Prod.fst) (X ∘ Prod.snd) ≤ p.MI X Y := by
  let q := p.twin Y
  have h : q.CMI Prod.snd (X ∘ Prod.fst) (fun _ => ()) ≤
      p.CMI Y X (fun _ => ()) :=
    p.CMI_draw (p.post Y ∘ Prod.fst) Y X (fun _ => ())
  rw [← CMI_unit]
  have h' := q.CMI_coarsen (fun _ => ()) (X := fun z => X z.1) (Y := Prod.snd)
    (U := X ∘ Prod.fst) (V := X ∘ Prod.snd) (fun _ _ a => a) (fun _ _ a => congrArg X a)
  rw [CMI_swap] at h
  rw [CMI_swap p Y] at h
  exact h'.trans (h.trans_eq (CMI_unit p X Y))

theorem twin_noise (μ N Z : Law G) (hz : Z.opp = Z) :
    let q := (μ.prod N).twin (fun a => a.1+a.2)
    q.err Z (Prod.fst ∘ Prod.fst) (Prod.fst ∘ Prod.snd)
      ≤ Z.cost N + (Z.cost N + N.rd N) := by
  let O := fun a : G × G => a.1 + a.2
  let q := (μ.prod N).twin O
  let X : (G × G) × (G × G) → G := Prod.snd ∘ Prod.snd
  let Y : (G × G) × (G × G) → G := fun i => -i.1.2
  have x : q.map X = N := by
    rw [show X = Prod.snd ∘ Prod.snd from rfl,map_comp]
    rw [show q = (μ.prod N).twin O from rfl,twin_draw,prod_snd]
  have y : q.map Y = N.opp := by
    change q.map (fun i => -(Prod.snd ∘ Prod.fst) i) = _
    rw [map_neg,map_comp]
    dsimp only [q,twin]
    rw [extend_fst,prod_snd]
  have e : q.map (fun i => i.1.1 - i.2.1) = q.map (fun i => X i + Y i) := by
    apply map_congr
    intro i hi
    have he := (μ.prod N).twin_record O hi
    simp only [X,Y,Function.comp_apply]
    rw [← sub_eq_add_neg]
    apply sub_eq_sub_iff_add_eq_add.mpr
    dsimp only [O] at he
    rw [he.symm,add_comm i.2.1]
  have b := q.mask Z N.opp X Y
  have b₁ := cost_opp Z N
  rw [hz] at b₁
  have b₂ := cost_opp N N.opp
  rw [x,y,b₁,b₂] at b
  change Z.cost (q.map (fun i => i.1.1 - i.2.1)) ≤ _
  rw [e,rd_self]
  exact b

theorem feasible.start (r : Law ι) (U : ι → AddSubgroup G)
    (N Z : Law G) (hz : Z.opp = Z) :
    r.feasible U Z (N.cost (r.bind (haar ∘ U))) 0
      (Z.cost N + (Z.cost N + N.rd N)) := by
  let μ := r.bind (haar ∘ U)
  let O := fun i : G × G => i.1 + i.2
  let P := (μ.prod N).twin O
  let X : (G × G) × (G × G) → G := Prod.fst ∘ Prod.fst
  let Y : (G × G) × (G × G) → G := Prod.fst ∘ Prod.snd
  let q := P.prod r
  refine ⟨((G × G) × (G × G)) × ι,Unit,inferInstance,inferInstance,q,Prod.snd,
    fun _ => (),X ∘ Prod.fst,Y ∘ Prod.fst,?_,?_,?_,?_,?_,?_⟩
  · apply q.models_unit _ _ r U (P.prod_snd r)
    change (P.prod r).map _ = _
    rw [prod_old]
    change P.map (Prod.fst ∘ Prod.fst) = μ
    rw [map_comp]
    dsimp only [P,twin]
    rw [extend_fst,prod_fst]
  · apply q.models_unit _ _ r U (P.prod_snd r)
    change (P.prod r).map _ = _
    rw [prod_old]
    change ((μ.prod N).twin O).map (Prod.fst ∘ Prod.snd) = μ
    rw [map_comp,twin_draw,prod_fst]
  · exact fun _ hi => by
      have h := q.mass_map_pos Prod.snd hi
      rw [show q.map Prod.snd = r from P.prod_snd r] at h
      exact h
  · rw [← CMI_map q Prod.fst X Y (fun _ => ()),show q.map Prod.fst = P from P.prod_fst r, CMI_unit]
    exact ((μ.prod N).twin_information Prod.fst O).trans_eq (cost_mi μ N)
  · exact le_of_eq (by simpa only [q,prod_snd] using q.CKL_unit Prod.snd)
  · change Z.cost ((P.prod r).map ((fun i => X i - Y i) ∘ Prod.fst)) ≤ _
    rw [prod_old]
    exact twin_noise μ N Z hz

end Law
end Cyclic

end

/-! ## 23. Bounds uniform in the number of steps -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

def budgetJ (L : ℝ) (s : ℕ) := 20*L*(2-1/((s:ℝ)+10))
def budgetD (L : ℝ) (s : ℕ) := 100*L*(10000*(2:ℝ)^s - ((s:ℝ)+10)^4)
def budgetN (s : ℕ) := 2*(s+10)^3

theorem budgetJ_le {L : ℝ} (hL : 0 ≤ L) (s : ℕ) :
    budgetJ L s ≤ 40*L := by
  have h : 0 ≤ 1/((s:ℝ)+10) := by positivity
  unfold budgetJ
  linarith only [mul_nonneg hL h]

theorem budgetD_le {L : ℝ} (hL : 0 ≤ L) (s : ℕ) :
    budgetD L s ≤ 1000000*L*(2:ℝ)^s := by
  unfold budgetD
  linarith only [mul_nonneg hL (pow_nonneg (show 0 ≤ (s:ℝ)+10 by positivity) 4)]

theorem budgetJ_step {L : ℝ} (hL : 0 ≤ L) (s : ℕ) :
    budgetJ L s + 2*((10*((s:ℝ)+10)*L)/(budgetN s)) ≤ budgetJ L (s+1) ∧
    budgetJ L s + 8*(L/((s:ℝ)+10)^2) ≤ budgetJ L (s+1) := by
  have hn : (0:ℝ) ≤ s := Nat.cast_nonneg _
  unfold budgetJ budgetN
  push_cast
  constructor
  · field_simp
    linarith only [hL, mul_nonneg hL hn, mul_nonneg hL (sq_nonneg (s:ℝ))]
  · field_simp
    linarith only [hL, mul_nonneg hL hn, mul_nonneg hL (sq_nonneg (s:ℝ))]

theorem budgetD_step {L : ℝ} (hL : 0 ≤ L) (s : ℕ) :
    2*budgetD L s + 2*((budgetN s : ℝ)*(10*((s:ℝ)+10)*L)) + budgetJ L s
      ≤ budgetD L (s+1) := by
  have h := budgetJ_le hL s
  unfold budgetD budgetN
  push_cast
  rw [pow_succ (2:ℝ)]
  have hn : (0:ℝ) ≤ s := Nat.cast_nonneg _
  linarith only [h,hL,mul_nonneg hL hn,mul_nonneg hL (pow_nonneg hn 2),
    mul_nonneg hL (pow_nonneg hn 3),mul_nonneg hL (pow_nonneg hn 4)]

def supply (Z : Law G) (L : ℝ) : Prop :=
  Z.opp = Z ∧ ∀ s : ℕ, ∃ N : Law G,
    N.rd Z ≤ ((s:ℝ)+10)*L ∧ Z.Affordable N (L/((s:ℝ)+10)^2)

theorem feasible.advance {r : Law ι} {U : ι → AddSubgroup G}
    {Z : Law G} {L : ℝ} {s : ℕ} (hz : Z.supply L) (hL : 0 ≤ L)
    (hf : r.feasible U Z (budgetJ L s) (budgetD L s) (budgetJ L s)) :
    (r.prod r).feasible (combine U) Z (budgetJ L (s+1)) (budgetD L (s+1))
      (budgetJ L (s+1)) := by
  obtain ⟨N,hd,ha⟩ := hz.2 s
  have hb : budgetJ L s + budgetJ L s + 2*N.rd Z ≤ 10*((s:ℝ)+10)*L := by
    linarith only [hd,budgetJ_le hL s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hL]
  have hn : 0 < budgetN s := by unfold budgetN; positivity
  exact (hf.step N _ _ (budgetN s) hn hz.1 ha hb).mono
    (budgetJ_step hL s).1 (budgetD_step hL s) (budgetJ_step hL s).2

theorem feasible.seed (r : Law ι) (U : ι → AddSubgroup G) (N Z : Law G)
    (L : ℝ) (hz : Z.supply L) (hd : N.rd Z ≤ L) (hN : N.rd N ≤ L)
    (hm : N.cost (r.bind (haar ∘ U)) ≤ L) :
    r.feasible U Z (budgetJ L 0) (budgetD L 0) (budgetJ L 0) := by
  have hL := (N.rd_nonneg N).trans hN
  have e := Z.cost_le_twice_rd N
  have h : Z.rd N.opp = N.rd Z := by
    rw [rd,rd,dif,opp_opp,H_opp,dif,hz.1,conv_comm,add_comm Z.H]
  rw [h] at e
  apply (feasible.start r U N Z hz.1).mono
  · unfold budgetJ
    rw [Nat.cast_zero]
    linarith only [hm,hL]
  · unfold budgetD
    simp
    norm_num
  · unfold budgetJ
    rw [Nat.cast_zero]
    linarith only [hN,hd,hL,e]

end Law
end Cyclic

end

/-! ## 24. Amplifying coverage by independent reference labels -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (r : Law ι) (U : ι → AddSubgroup G)

def coverage (W : AddSubgroup G) : ℝ := r.avg (fun i => if U i ≤ W then 1 else 0)

omit [Fintype G] in
theorem coverage_mono {V W : AddSubgroup G} (h : V ≤ W) :
    r.coverage U V ≤ r.coverage U W := by
  apply avg_mono
  intro i _
  by_cases hi : U i ≤ V
  · simp [hi,hi.trans h]
  · rw [if_neg hi]
    split <;> norm_num

def penalty (c : ℝ) (W : AddSubgroup G) : ℝ :=
  if r.coverage U W < Real.exp (-c)
  then Real.exp (-c*(supportSet W).card)
  else 0

theorem penalty_nonneg (c : ℝ) (W : AddSubgroup G) : 0 ≤ r.penalty U c W := by
  rw [penalty]
  split <;> positivity

theorem penalty_small (c : ℝ) (hc : 0 ≤ c) (W : AddSubgroup G) :
    r.penalty U c W ≤ 1 := by
  rw [penalty]
  split
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
      (Nat.cast_nonneg _))
  · norm_num

theorem card_step {W V : AddSubgroup G} (h : ¬ V ≤ W) :
    (supportSet W).card + 1 ≤ (supportSet (W ⊔ V)).card := by
  apply Nat.succ_le_of_lt
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp only [supportSet,mem_filter,mem_univ,true_and] at *
    exact AddSubgroup.mem_sup_left hx
  · intro hf
    apply h
    intro x hx
    have h' : x ∈ supportSet (W ⊔ V) := by
      simp [supportSet,AddSubgroup.mem_sup_right hx]
    simpa [supportSet] using hf h'

theorem penalty_one (c : ℝ) (hc : 2 ≤ c) (W : AddSubgroup G) :
    r.avg (fun i => r.penalty U c (W ⊔ U i)) ≤ Real.exp (-c/2) * r.penalty U c W := by
  have hc' : 0 ≤ c := by linarith
  by_cases h : r.coverage U W < Real.exp (-c)
  · have h1 : r.avg (fun i => r.penalty U c (W ⊔ U i)) ≤
        r.avg (fun i => ((if U i ≤ W then 1 else 0) + Real.exp (-c))*r.penalty U c W) := by
      apply avg_mono
      intro i _
      by_cases e : U i ≤ W
      · rw [sup_eq_left.mpr e,if_pos e,add_mul,one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (r.penalty_nonneg U c W))
      · rw [if_neg e,zero_add,penalty,penalty,if_pos h,← Real.exp_add]
        split
        · apply Real.exp_le_exp.mpr
          have hh : ((supportSet W).card:ℝ) + 1 ≤ (supportSet (W ⊔ U i)).card := by
            exact_mod_cast card_step e
          linarith only [mul_le_mul_of_nonneg_left hh hc']
        · exact (Real.exp_pos _).le
    rw [avg_mul,avg_add,avg_const] at h1
    apply h1.trans
    apply mul_le_mul_of_nonneg_right _ (r.penalty_nonneg U c W)
    change r.coverage U W + Real.exp (-c) ≤ _
    have hd : 2 ≤ Real.exp (c/2) := by linarith [Real.add_one_le_exp (c/2)]
    calc
      _ ≤ 2*Real.exp (-c) := by linarith
      _ ≤ Real.exp (c/2)*Real.exp (-c) := mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · rw [penalty,if_neg h,mul_zero]
    apply avg_of_le
    intro i _
    have hh := (not_lt.mp h).trans (r.coverage_mono U (show W ≤ W ⊔ U i from le_sup_left))
    rw [penalty,if_neg hh.not_gt]

theorem amplification (Z : Law G) (L c : ℝ) (hL : 0 ≤ L) (hc : 2 ≤ c)
    (hs : Z.supply L) (hf : r.feasible U Z (budgetJ L 0) (budgetD L 0) (budgetJ L 0)) (s : ℕ) :
    ∃ (ε : Type) (_ : Fintype ε) (P : Law ε) (V : ε → AddSubgroup G),
      P.feasible V Z (budgetJ L s) (budgetD L s) (budgetJ L s) ∧
      ∀ W, P.avg (fun i => r.penalty U c (W ⊔ V i)) ≤
        Real.exp (-c/2*(2:ℝ)^s) * r.penalty U c W := by
  induction s with
  | zero =>
    refine ⟨ι,inferInstance,r,U,hf,?_⟩
    intro W
    simpa using r.penalty_one U c hc W
  | succ s ih =>
    obtain ⟨ε,inst,P,V,hf',h⟩ := ih
    refine ⟨ε × ε,inferInstance,P.prod P,combine V,hf'.advance hs hL,?_⟩
    intro W
    let a := Real.exp (-c/2*(2:ℝ)^s)
    rw [avg_prod]
    simp only [combine,← sup_assoc]
    calc
      _ ≤ P.avg (fun i => a*r.penalty U c (W ⊔ V i)) :=
        P.avg_mono (fun i _ => h (W ⊔ V i))
      _ ≤ a*(a*r.penalty U c W) := by
        rw [avg_smul]
        exact mul_le_mul_of_nonneg_left (h W) (Real.exp_pos _).le
      _ = _ := by
        dsimp only [a]
        rw [← mul_assoc,← Real.exp_add,pow_succ]
        congr 2
        ring

end Law
end Cyclic

end

/-! ## 25. Transfer by relative entropy and selection of a subgroup -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem gibbs (q p : Law ω) (hq : q.dominated (fun i => i) p) (F : ω → ℝ)
    (hF : ∀ i, 0 < F i) :
    q.avg (fun i => Real.log (F i)) ≤ q.KL p + p.avg F - 1 := by
  suffices h : (∑ i, (q.mass i * Real.log (F i) - q.mass i * (-Real.log (p.mass i)) +
      q.mass i * (-Real.log (q.mass i)) + q.mass i)) ≤ ∑ i, p.mass i * F i by
    simp only [sum_add_distrib,sum_sub_distrib,q.total] at h
    unfold KL H avg
    linarith only [h]
  apply sum_le_sum
  intro i _
  rcases (q.nn i).eq_or_lt with he|hi
  · simp only [← he,zero_mul,sub_self,add_zero]
    exact mul_nonneg (p.nn i) (hF i).le
  · have hp := hq i hi
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hp (hF i)) hi)) hi.le
    rw [Real.log_div (mul_pos hp (hF i)).ne' hi.ne',
        Real.log_mul hp.ne' (hF i).ne',mul_sub (q.mass i) _ 1,mul_div_cancel₀ _ hi.ne'] at h
    linarith only [h]

theorem low_value (q : Law ω) (F : ω → ℝ) (A : ℝ) (ha : q.avg F < A) :
    ∃ i, 0 < q.mass i ∧ F i < A := by
  by_contra! h
  exact ha.not_ge (q.le_avg h)

theorem selected_label (q p : Law ω) (hq : q.dominated (fun i => i) p)
    (d L : ℝ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hK : q.KL p ≤ 1000000*L*d) (g f : ω → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hf : ∀ i, 0 ≤ f i) (h1 : p.avg g ≤ 1) (h2 : q.avg f ≤ 80*L) :
    ∃ i, Real.log (1+g i) < 2000000*L*d ∧ f i ≤ 2000000*L := by
  have hd' : 0 < d := by linarith
  have hm := gibbs q p hq (fun i => 1+g i) (fun i => add_pos_of_pos_of_nonneg one_pos (hg i))
  rw [avg_add,avg_const] at hm
  have hh : q.avg (fun i => Real.log (1+g i) + f i*d) < 2000000*L*d := by
    rw [avg_add,avg_mul]
    have h3 : 1 ≤ L*d := one_le_mul_of_one_le_of_one_le hL hd
    linarith only [hm,h1,hK,mul_le_mul_of_nonneg_right h2 hd'.le,h3]
  obtain ⟨i,_,hi⟩ := q.low_value _ _ hh
  refine ⟨i,?_,?_⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (hf i) hd'.le)) hi
  · have hl := Real.log_nonneg (le_add_of_nonneg_right (hg i) : 1 ≤ 1+g i)
    exact le_of_mul_le_mul_right (by linarith only [hi,hl]) hd'

theorem two_power_bound (s : ℕ) : (s:ℝ)+1 ≤ 2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [show 0 ≤ (s:ℝ) from Nat.cast_nonneg _]

theorem select_subgroup (r : Law ι) (U : ι → AddSubgroup G) (Z : Law G)
    (L : ℝ) (hL : 1 ≤ L) (hs : Z.supply L)
    (hf : r.feasible U Z (budgetJ L 0) (budgetD L 0) (budgetJ L 0)) :
    ∃ W : AddSubgroup G, Z.cost (haar W) ≤ 2000000*L ∧
      Real.exp (-(10000000*L)) ≤ r.coverage U W := by
  let s := 4 * Fintype.card G
  let d : ℝ := 2^s
  let c := 10000000*L
  have hc : 2 ≤ c := by dsimp [c]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hmax : 4*(Fintype.card G:ℝ)+1 ≤ d := by
    simpa [s,d] using two_power_bound s
  have hd : 1 ≤ d := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card G)]
  obtain ⟨ε,inst,P,V,hf',h⟩ := amplification r U Z L c hL0 hc hs hf s
  obtain ⟨q,hq,hK,hf''⟩ := hf'.mixture
  let g := fun x => Real.exp (c/2*d) * r.penalty U c (V x)
  have h1 : P.avg g ≤ 1 := by
    have e := h ⊥
    simp only [sup_eq_right.mpr bot_le] at e
    dsimp only [g]
    rw [avg_smul]
    apply le_trans (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)
    rw [← mul_assoc,← Real.exp_add]
    have he : c/2*d + -c/2*2^s = 0 := by unfold d; ring
    rw [he,Real.exp_zero,one_mul]
    exact r.penalty_small U c (by linarith) _
  have h2 : q.avg (fun i => Z.cost (haar (V i))) ≤ 80*L :=
    hf''.trans (by linarith only [budgetJ_le hL0 s])
  obtain ⟨i,hg,hi⟩ := selected_label q P hq d L hd hL
    (hK.trans (budgetD_le hL0 s)) g _ (fun i => mul_nonneg (Real.exp_pos _).le
      (r.penalty_nonneg U c (V i))) (fun i => cost_nonneg _ _) h1 h2
  refine ⟨V i,hi,?_⟩
  by_contra! hlt
  change r.coverage U (V i) < Real.exp (-c) at hlt
  have hh : c/2*d + -c*(supportSet (V i)).card ≤ Real.log (1+g i) := by
    dsimp only [g]
    rw [penalty,if_pos hlt,← Real.exp_add]
    exact Real.le_log_iff_exp_le (by positivity) |>.mpr (le_add_of_nonneg_left one_pos.le)
  have hcard : ((supportSet (V i)).card:ℝ) ≤ Fintype.card G := by
    exact_mod_cast Finset.card_le_univ (supportSet (V i))
  have hbound : 0 ≤ d - 4*((supportSet (V i)).card:ℝ) := by linarith
  dsimp only [c] at hh
  linarith only [hh,hg,mul_nonneg hL0 hbound,mul_nonneg hL0 (show 0 ≤ d by linarith)]

theorem noisy_of_supply (r : Law ι) (U : ι → AddSubgroup G) (N Z : Law G)
    (L : ℝ) (hL : 1 ≤ L) (hs : Z.supply L) (hd : N.rd Z ≤ L) (hN : N.rd N ≤ L)
    (hm : N.cost (r.bind (haar ∘ U)) ≤ L) :
    ∃ W : AddSubgroup G, N.cost (haar W) ≤ 2000002*L ∧
      Real.exp (-(10000000*L)) ≤ r.coverage U W := by
  obtain ⟨W,h,h'⟩ := select_subgroup r U Z L hL hs (feasible.seed r U N Z L hs hd hN hm)
  exact ⟨W,(N.comparison Z (haar W)).trans (by linarith only [h,hd]),h'⟩

end Law
end Cyclic

end

/-! ## 26. Entropy of three relative positions -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

def delta (x : G × G) : G := x.2 - x.1

def posterior (P Q : Law G) (z : G) := ((P.prod Q).post delta z).map Prod.fst

def link (P Q : Law G) := (P.prod Q).map delta

def span3 (P Q R : Law G) : Law (G × G) :=
  ((P.prod Q).prod R).map (fun i => (i.1.2-i.1.1,i.2-i.1.1))

variable (P Q R : Law G)

theorem link_as : P.link Q = Q.dif P := by
  apply avg_ext
  intro f
  simp only [link,delta,avg_map,avg_prod,avg_dif]
  rw [avg_swap]

theorem dif_H : (P.dif Q).H = (Q.dif P).H := by
  rw [← opp_dif,H_opp]

theorem posterior_entropy :
    (P.link Q).avg (fun z => (P.posterior Q z).H) = P.H+Q.H-(P.dif Q).H := by
  have h : (P.prod Q).ent (Prod.fst ⊗ᵥ delta) = (P.prod Q).H := by
    rw [← ent_id (P.prod Q)]
    apply ent_eq
    rintro ⟨x,y⟩ ⟨x',y'⟩
    simp [pair,delta,and_congr_right_iff]
    intro h
    rw [h]
    simp
  have e := (P.prod Q).chain Prod.fst delta
  rw [cond,h,prod_H,ent] at e
  rw [← dif_H Q P,← link_as]
  exact e.symm

theorem span3_minor : (P.span3 Q R).map Prod.fst = P.link Q := by
  apply avg_ext
  intro f
  simp [span3,link,delta]

theorem span3_other : (P.span3 Q R).map Prod.snd = P.link R := by
  apply avg_ext
  intro f
  simp [span3,link,delta]

theorem span3_subadd : (P.span3 Q R).H ≤ (P.dif Q).H+(P.dif R).H := by
  have h := (P.span3 Q R).subadd Prod.fst Prod.snd
  have e : (P.span3 Q R).ent (Prod.fst ⊗ᵥ Prod.snd) = (P.span3 Q R).H :=
    ent_id _
  rw [e,ent,ent,span3_minor,span3_other,link_as,link_as,dif_H Q,dif_H R] at h
  exact h

theorem span3_flip : (P.span3 Q R).H = (P.span3 R Q).H := by
  have e : (P.span3 Q R).map Prod.swap = P.span3 R Q := by
    apply avg_ext
    intro f
    simp only [span3,avg_map,avg_prod,Prod.swap_prod_mk]
    apply avg_congr
    intro x _
    rw [avg_swap]
  rw [← e,H_map_inj]
  exact Prod.swap_injective

theorem span3_swap : (P.span3 Q R).H = (Q.span3 P R).H := by
  let f := fun x : G × G => (-x.1, x.2-x.1)
  have he : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    simp only [f,Prod.mk.injEq,neg_inj] at e
    obtain ⟨rfl,h⟩ := e
    rw [sub_left_inj] at h
    rw [h]
  have e : (P.span3 Q R).map f = Q.span3 P R := by
    apply avg_ext
    intro g
    simp only [span3,avg_map,avg_prod,f]
    rw [avg_swap]
    apply avg_congr
    intro x _
    apply avg_congr
    intro y _
    apply avg_congr
    intro z _
    rw [neg_sub,sub_sub_sub_cancel_right]
  rw [← e, H_map_inj _ _ he]

theorem span3_chain :
    (P.link Q).avg (fun z => ((P.posterior Q z).dif R).H) =
      (P.span3 Q R).H - (P.dif Q).H := by
  let w := P.prod Q
  let X := fun i : G × G => -i.1
  have h := (w.prod R).cond_kernel _ _ _ (w.kernel_noise X delta R)
  have hx : (w.prod R).ent ((observe X) ⊗ᵥ (delta ∘ Prod.fst)) = (P.span3 Q R).H := by
    rw [ent_swap,ent]
    congr 1
    apply avg_ext
    intro g
    simp [observe,X,w,span3,delta,pair,sub_eq_add_neg,add_comm]
  have hy : (w.prod R).ent (delta ∘ Prod.fst) = (P.dif Q).H := by
    rw [ent,prod_old]
    exact congrArg H (P.link_as Q) |>.trans (Q.dif_H P)
  rw [cond,hx,hy,avg_prod] at h
  simp only [Function.comp_apply,avg_const] at h
  rw [h,link,avg_map]
  apply avg_congr
  intro i _
  rw [dif_H,dif,conv_comm]
  have ht : (P.posterior Q (delta i)).opp = (w.post delta (delta i)).map X := by
    rw [opp,posterior,map_map]
  rw [ht]

end Law
end Cyclic

end

/-! ## 27. The Ruzsa distance inequality for posterior laws -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι τ σ : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ]

variable {G : Type} [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
theorem kernel_prod (p : Law ω) (q : Law ι)
    (X : ω → G) (Y : ι → G) (T : ω → τ) (U : ι → σ) :
    (p.prod q).kernel (fun i => (X i.1, Y i.2)) (fun i => (T i.1, U i.2))
      (fun z => ((p.post T z.1).map X).prod ((q.post U z.2).map Y)) := by
  rw [kernel_iff]
  intro f
  rw [avg_prod,avg_prod]
  have hx := (p.kernel_iff _ _ _).mp (p.kernel_post X T)
  have hy := (q.kernel_iff _ _ _).mp (q.kernel_post Y U)
  calc
    _ = p.avg (fun i => q.avg (fun j => ((q.post U (U j)).map Y).avg
        (fun y => f (T i,U j) (X i,y)))) := by
      exact p.avg_congr (fun i _ => hy (fun u y => f (T i,u) (X i,y)))
    _ = _ := by
      simp only [avg_prod]
      rw [p.avg_swap q,p.avg_swap q]
      apply avg_congr
      intro j _
      exact hx (fun t x => ((q.post U (U j)).map Y).avg (fun y => f (t,U j) (x,y)))

theorem cond_dif (p : Law ω) (q : Law ι)
    (X : ω → G) (Y : ι → G) (T : ω → τ) (U : ι → σ) :
    (p.prod q).cond (fun i => X i.1 - Y i.2) (fun i => (T i.1,U i.2)) =
      (p.map T).avg (fun t => (q.map U).avg (fun u =>
        (((p.post T t).map X).dif ((q.post U u).map Y)).H)) := by
  have h := (p.prod q).kernel_comp _ _ _ (p.kernel_prod q X Y T U)
    (fun a => a.1 - a.2)
  have e (P Q : Law G) : (P.prod Q).map (fun a => a.1-a.2) = P.dif Q := by
    apply avg_ext
    intro f
    simp
  have hh := (p.prod q).cond_kernel _ _ _ h
  simp only [avg_prod,e] at hh
  simp only [avg_map q U,avg_map p T]
  exact hh

variable (P Q R S : Law G)

theorem fibre_entropy :
    (P.link Q).avg (fun z => (R.link S).avg
      (fun w => ((P.posterior Q z).dif (R.posterior S w)).H)) +
      ((P.link Q).dif (R.link S)).H ≤ (P.dif R).H + (Q.dif S).H := by
  let q := (P.prod Q).prod (R.prod S)
  let X := fun i : (G × G) × G × G => i.1.1-i.2.1
  let Y := fun i : (G × G) × G × G => i.1.2-i.2.2
  let T := fun i : (G × G) × G × G => (delta i.1,delta i.2)
  let U := fun i : (G × G) × G × G => delta i.1-delta i.2
  have ht : q.cond X T = (P.link Q).avg (fun z => (R.link S).avg
      (fun w => ((P.posterior Q z).dif (R.posterior S w)).H)) :=
    (P.prod Q).cond_dif (R.prod S) Prod.fst Prod.fst delta delta
  have hu : q.ent U = ((P.link Q).dif (R.link S)).H := by
    unfold ent
    congr 1
    apply avg_ext
    intro f
    simp [q,U,link]
  have he : q.ent (X ⊗ᵥ U) = q.ent (X ⊗ᵥ Y) := by
    have h (i) : U i = Y i - X i := by
      dsimp [U,Y,X,delta]
      abel
    apply ent_eq
    intro i j
    rw [pair_eq_iff,pair_eq_iff,h,h]
    exact and_congr_right fun hh => by rw [hh]; simp
  have hx : q.ent X = (P.dif R).H := by
    unfold ent
    congr 1
    apply avg_ext
    intro f
    simp [q,X]
  have hy : q.ent Y = (Q.dif S).H := by
    unfold ent
    congr 1
    apply avg_ext
    intro f
    simp [q,Y]
  have hd : determines T U := fun i j e => congrArg (fun a : G × G => a.1 - a.2) e
  rw [← ht,← hu,← hx,← hy]
  apply le_trans (add_le_add_left (q.cond_le_cond X hd) _)
  rw [cond,sub_add_cancel,he]
  exact q.subadd _ _

theorem fibre_distance :
    (P.link Q).avg (fun z => (R.link S).avg
      (fun w => (P.posterior Q z).rd (R.posterior S w))) +
        (P.link Q).rd (R.link S) ≤ P.rd R + Q.rd S := by
  have e := fibre_entropy P Q R S
  have h := P.posterior_entropy Q
  have h' := R.posterior_entropy S
  have m : (P.link Q).H = (P.dif Q).H := by rw [link_as,dif_H]
  have m' : (R.link S).H = (R.dif S).H := by rw [link_as,dif_H]
  simp only [rd,div_eq_mul_inv,avg_sub,avg_mul,avg_add,avg_const]
  linarith only [e,h,h',m,m']

theorem posterior_loss :
    P.H - (P.link Q).avg (fun z => (P.posterior Q z).H) =
      Q.cost P.opp := by
  rw [posterior_entropy,dif_H]
  change P.H - (P.H + Q.H - (Q.dif P).H) = (Q.dif P).H - Q.H
  ring

theorem link_rd (N : Law G) : (P.link Q).rd N ≤ Q.rd N + Q.cost P.opp / 2 := by
  have h := Q.diminish P.opp N.opp
  rw [link_as]
  unfold rd cost dif at *
  linarith only [h]

def optimum (X Y N : Law G) : Prop :=
  ∀ P Q : Law G, X.rd Y + (X.rd N + Y.rd N)/100 ≤
    P.rd Q + (P.rd N + Q.rd N)/100

theorem posterior_advance (N : Law G) (h : Q.optimum S N) :
    (P.link Q).avg (fun z => (R.link S).avg
      (fun w => (P.posterior Q z).rd (R.posterior S w))) ≤
        P.rd R + (Q.cost P.opp + S.cost R.opp)/200 := by
  linarith only [h (P.link Q) (R.link S),P.link_rd Q N,R.link_rd S N,
    P.fibre_distance Q R S]

end Law
end Cyclic

end

/-! ## 28. Scalar identities for joining mixtures of conditional laws -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
set_option autoImplicit false

structure Mix (G : Type) [Fintype G] where
  Idx : Type
  [fin : Fintype Idx]
  prob : Law Idx
  item : Idx → Law G

attribute [instance] Mix.fin

namespace Mix

variable {G : Type} [Fintype G]

def avg (m : Mix G) (f : Law G → ℝ) := m.prob.avg (fun i => f (m.item i))

def const (P : Law G) : Mix G where
  Idx := Unit
  prob := Law.pure ()
  item _ := P

def H (m : Mix G) := m.avg Law.H

variable (A B C : Mix G) (f g : Law G → ℝ)

@[simp] theorem avg_const (c : ℝ) : A.avg (fun _ => c) = c := by simp [avg]

@[simp] theorem const_avg (P : Law G) : (const P).avg f = f P := by exact (Law.pure ()).avg_const (f P)

@[simp] theorem const_H (P : Law G) : (const P).H = P.H := by simp [H]

theorem avg_add : A.avg (fun p => f p + g p) = A.avg f + A.avg g := by
  simp only [avg,Law.avg_add]

theorem avg_sub : A.avg (fun p => f p - g p) = A.avg f - A.avg g := by
  simp only [avg,Law.avg_sub]

theorem avg_div (x : ℝ) : A.avg (fun p => f p / x) = A.avg f / x := by
  simp only [avg,div_eq_mul_inv,Law.avg_mul]

theorem avg_mul (x : ℝ) : A.avg (fun p => f p * x) = A.avg f * x := by
  simp only [avg,Law.avg_mul]

theorem avg_smul (x : ℝ) : A.avg (fun p => x * f p) = x * A.avg f := by
  simp only [avg,Law.avg_smul]

theorem avg_swap (u : Law G → Law G → ℝ) :
    A.avg (fun p => B.avg (u p)) = B.avg (fun q => A.avg (fun p => u p q)) := by
  exact A.prob.avg_swap B.prob (fun i j => u (A.item i) (B.item j))

theorem avg_congr {f g : Law G → ℝ} (h : ∀ x, f x = g x) : A.avg f = A.avg g :=
  congrArg _ (funext h)

theorem avg_le {f g : Law G → ℝ} (h : ∀ x, f x ≤ g x) : A.avg f ≤ A.avg g :=
  A.prob.avg_mono fun _ _ => h _

theorem le_avg {f : Law G → ℝ} {u : ℝ} (h : ∀ x, u ≤ f x) : u ≤ A.avg f :=
  A.prob.le_avg fun _ _ => h _

theorem avg_lt {f : Law G → ℝ} {u : ℝ} (h : A.avg f < u) : ∃ x, f x < u := by
  obtain ⟨i,_,hi⟩ := A.prob.low_value (fun j => f (A.item j)) u h
  exact ⟨A.item i,hi⟩

variable [AddCommGroup G]

def R : ℝ := A.avg fun p => B.avg fun q => (p.dif q).H
def d : ℝ := A.avg fun p => B.avg fun q => p.rd q
def J : ℝ := A.avg fun p => B.avg fun q => C.avg fun r => (p.span3 q r).H

def join : Mix G where
  Idx := (A.Idx × B.Idx) × G
  prob := (A.prob.prod B.prob).extend (fun i => (A.item i.1).link (B.item i.2))
  item i := (A.item i.1.1).posterior (B.item i.1.2) i.2

theorem avg_join : (A.join B).avg f =
    A.avg (fun p => B.avg fun q => (p.link q).avg fun z => f (p.posterior q z)) := by
  change ((A.prob.prod B.prob).extend (fun i => (A.item i.1).link (B.item i.2))).avg
      (fun i => f ((A.item i.1.1).posterior (B.item i.1.2) i.2)) = _
  rw [Law.avg_extend,Law.avg_prod]
  rfl

theorem d_as : A.d B = A.R B - (A.H + B.H)/2 := by
  simp only [d,R,H,Law.rd,avg_sub,avg_div,avg_add,avg_const]

theorem R_comm : A.R B = B.R A := by
  unfold R
  rw [avg_swap]
  exact B.avg_congr (fun y => A.avg_congr (fun x => x.dif_H y))

theorem d_comm : A.d B = B.d A := by
  rw [d_as,d_as,R_comm,add_comm]

theorem d_triangle : A.d C ≤ A.d B + B.d C := by
  unfold d
  rw [← A.avg_const (B.avg fun q => C.avg fun r => q.rd r),← avg_add]
  apply avg_le
  intro p
  rw [← B.avg_const (C.avg fun r => p.rd r),← B.avg_add]
  apply avg_le
  intro q
  rw [← C.avg_const (p.rd q),← C.avg_add]
  exact C.avg_le (fun r => p.rd_triangle q r)

theorem H_join : (A.join B).H = A.H + B.H - A.R B := by
  simp only [H,avg_join,Law.posterior_entropy,avg_sub,avg_add,avg_const,R]

theorem J_flip : A.J B C = A.J C B := by
  apply A.avg_congr
  intro p
  rw [avg_swap]
  exact C.avg_congr fun r => B.avg_congr fun q => p.span3_flip q r

theorem J_swap : A.J B C = B.J A C := by
  unfold J
  rw [avg_swap]
  exact B.avg_congr fun q => A.avg_congr fun p =>
    C.avg_congr fun r => p.span3_swap q r

theorem J_bound : A.J B C ≤ A.R B + A.R C := by
  unfold J R
  rw [← avg_add]
  apply avg_le
  intro p
  rw [← B.avg_const (C.avg fun r => (p.dif r).H),← B.avg_add]
  apply B.avg_le
  intro q
  rw [← C.avg_const (p.dif q).H,← C.avg_add]
  exact C.avg_le fun r => p.span3_subadd q r

theorem R_join : (A.join B).R C = A.J B C - A.R B := by
  unfold R J
  rw [avg_join,← avg_sub]
  apply avg_congr
  intro p
  rw [← B.avg_sub]
  apply B.avg_congr
  intro q
  rw [← C.avg_const (p.dif q).H,← C.avg_sub]
  have h := (p.link q).avg_swap C.prob (fun z i => ((p.posterior q z).dif (C.item i)).H)
  apply h.trans
  exact C.avg_congr fun r => p.span3_chain q r

theorem H_triple : ((A.join B).join C).H = A.H+B.H+C.H-A.J B C := by
  rw [H_join,H_join,R_join]
  ring

theorem H_rotate : ((A.join B).join C).H = (A.join (C.join B)).H := by
  rw [H_triple,H_join,H_join,R_comm A,R_join,J_swap C B,J_flip B C,J_swap B A,J_flip A]
  ring

theorem join_smoother : (A.join B).R C ≤ A.R C := by
  rw [R_join]
  linarith only [A.J_bound B C]

theorem joint_price :
    (A.join B).R C - (A.join B).H ≤ A.R C - A.H + (B.R C - B.H) := by
  rw [R_join,H_join,J_swap A B,J_flip B A,J_swap B C]
  linarith only [C.J_bound B A,C.R_comm A,C.R_comm B]

end Mix
end Cyclic

end

/-! ## 29. Posterior iteration and the two-block bound -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Mix
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

variable (A B : Mix G) (X Y N : Law G)

def inc := A.R (const X) - X.H

theorem inc_avg : A.inc X = A.avg (fun p => X.cost p.opp) := by
  unfold inc R
  simp only [const_avg]
  rw [← A.avg_const X.H,← A.avg_sub]
  apply avg_congr
  intro p
  rw [Law.dif_H]
  rfl

theorem inc_pos : 0 ≤ A.inc X := by
  rw [inc_avg]
  exact A.le_avg (fun _ => Law.cost_nonneg _ _)

theorem join_advance (h : X.optimum Y N) :
    (A.join (const X)).d (B.join (const Y)) ≤ A.d B + (A.inc X + B.inc Y)/200 := by
  unfold d
  simp only [avg_join,const_avg]
  rw [inc_avg,inc_avg]
  have he : A.avg (fun p => B.avg fun r =>
      (p.link X).avg (fun z => (r.link Y).avg fun w =>
        (p.posterior X z).rd (r.posterior Y w))) ≤
      A.avg (fun p => B.avg fun r => p.rd r + (X.cost p.opp + Y.cost r.opp)/200) :=
    A.avg_le (fun p => B.avg_le (fun r => p.posterior_advance X r Y N h))
  simp only [avg_add,avg_div,avg_const] at he
  apply le_trans _ he
  apply avg_le
  intro p
  exact le_of_eq ((p.link X).avg_swap B.prob (fun z i => ((B.item i).link Y).avg
    fun w => (p.posterior X z).rd ((B.item i).posterior Y w)))

def ladder : ℕ → Mix G
  | 0 => const X
  | n+1 => (ladder n).join (const X)

theorem ladder_step (n : ℕ) : ladder X (n+1) = (ladder X n).join (const X) := rfl

def loss (n : ℕ) := X.H - (ladder X n).H

@[simp] theorem loss_zero : loss X 0 = 0 := by simp [loss,ladder]

theorem loss_succ (n : ℕ) :
    loss X (n+1) = loss X n + (ladder X n).inc X := by
  rw [loss,ladder,H_join,const_H,loss,inc]
  ring

theorem loss_mono : Monotone (loss X) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [loss_succ]
  exact le_add_of_nonneg_right (inc_pos _ _)

theorem loss_pos (n : ℕ) : 0 ≤ loss X n := by
  simpa using loss_mono X (Nat.zero_le n)

theorem inc_anti : Antitone (fun n => (ladder X n).inc X) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [inc,ladder]
  exact sub_le_sub (join_smoother _ _ _) le_rfl

theorem loss_inc (n : ℕ) :
    (n:ℝ)*(ladder X n).inc X ≤ loss X n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := inc_anti X (Nat.le_succ n)
    rw [Nat.cast_succ,loss_succ]
    apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+1 by positivity))
    rw [add_mul,one_mul]
    exact add_le_add_left ih _

theorem mesh (n m : ℕ) : ((ladder X n).join (ladder X m)).H = (ladder X (n+m+1)).H := by
  induction m generalizing n with
  | zero => simp only [ladder]
  | succ m ih =>
    rw [ladder_step X m,← H_rotate,← ladder_step X n,ih]
    rw [show n+1+m+1 = n+(m+1)+1 by omega]

theorem loss_double (n : ℕ) :
    loss X (n+n+1) = loss X n + (ladder X n).d (ladder X n) := by
  rw [loss,← mesh X n n,H_join,loss,d_as]
  ring

theorem leader (h : X.optimum Y N) (n : ℕ) :
    (ladder X n).d (ladder Y n) ≤ X.rd Y + (loss X n + loss Y n)/200 := by
  induction n with
  | zero => simp [ladder,d]
  | succ n ih =>
    rw [ladder_step X n,ladder_step Y n,loss_succ,loss_succ]
    apply le_trans (join_advance _ _ X Y N h)
    linarith only [ih]

theorem two_loss (h : X.optimum Y N) (n : ℕ) :
    loss X (n+n+1) + loss Y (n+n+1) ≤
      (51/50)*(loss X n + loss Y n) + 4*X.rd Y := by
  rw [loss_double,loss_double]
  let A := ladder X n
  let B := ladder Y n
  linarith only [d_triangle A B A,d_triangle B A B,A.d_comm B,leader X Y N h n]

theorem mask_grow (D : Law G) (n : ℕ) :
    (ladder X n).avg (fun p => p.cost D.opp) ≤ ((n:ℝ)+1) * X.cost D.opp := by
  have e (M : Mix G) :
      M.avg (fun p => p.cost D.opp) = M.R (const D) - M.H := by
    simp only [R,H,const_avg,Law.cost,Law.dif,avg_sub]
  rw [e]
  induction n with
  | zero => rw [← e,ladder,const_avg,Nat.cast_zero,zero_add,one_mul]
  | succ n ih =>
    rw [ladder_step X n]
    apply le_trans (joint_price (ladder X n) (const X) (const D))
    rw [← e (const X),const_avg,Nat.cast_succ,add_mul _ 1,one_mul]
    exact add_le_add_left ih _

end Mix
end Cyclic

end

/-! ## 30. A variational minimizer on compact probability simplices -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω : Type}
  [Fintype ω]

instance lawTopology : TopologicalSpace (Law ω) :=
  TopologicalSpace.induced Law.mass inferInstance

theorem lawCompact : IsCompact (Set.univ : Set (Law ω)) := by
  rw [(Topology.IsInducing.induced (Law.mass : Law ω → ω → ℝ)).isCompact_iff,Set.image_univ]
  have e : Set.range (Law.mass : Law ω → ω → ℝ) =
      Set.Icc (0 : ω → ℝ) 1 ∩ {f | ∑ i, f i = 1} := by
    ext f
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.nn,p.le_one⟩,p.total⟩
    · rintro ⟨⟨h,_⟩,ht⟩
      exact ⟨⟨f,h,ht⟩,rfl⟩
  rw [e]
  apply isCompact_Icc.inter_right
  exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const

theorem mass_cont (x : ω) :
    Continuous (fun p : Law ω => p.mass x) :=
  (continuous_apply x).comp (continuous_induced_dom (f := Law.mass))

variable {α : Type} [TopologicalSpace α]

theorem H_comp (P : α → Law ω) (h : ∀ i, Continuous (fun a => (P a).mass i)) :
    Continuous (fun a => (P a).H) := by
  unfold H avg
  apply continuous_finsetSum
  intro i _
  simp only [mul_neg]
  exact (Real.continuous_mul_log.comp (h i)).neg

theorem H_cont (P : α → Law ω) (h : Continuous P) : Continuous (fun a => (P a).H) :=
  H_comp P (fun i => (mass_cont i).comp h)

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem rd_cont (P Q : α → Law G) (h : Continuous P) (h' : Continuous Q) :
    Continuous (fun a => (P a).rd (Q a)) := by
  refine Continuous.sub ?_
    (((H_cont P h).add (H_cont Q h')).div_const (2:ℝ))
  apply H_comp
  intro z
  have he (a) : ((P a).dif (Q a)).mass z =
      ∑ x, (P a).mass x * ∑ y, (Q a).mass y * (if x-y=z then 1 else 0) := by
    have hh := ((P a).dif (Q a)).avg_ite (fun x => x) z
    rw [map_id,avg_dif] at hh
    exact hh.symm
  simp_rw [he]
  apply continuous_finsetSum
  intro x _
  refine ((mass_cont x).comp h).mul ?_
  apply continuous_finsetSum
  intro y _
  exact ((mass_cont y).comp h').mul continuous_const

def objective (N : Law G) (z : Law G × Law G) :=
  z.1.rd z.2 + (z.1.rd N + z.2.rd N)/100

theorem objective_cont (N : Law G) : Continuous (objective N) := by
  let P : Law G × Law G → Law G := Prod.fst
  let Q : Law G × Law G → Law G := Prod.snd
  let C : Law G × Law G → Law G := fun _ => N
  have h₁ := rd_cont P Q continuous_fst continuous_snd
  have h₂ := rd_cont P C continuous_fst continuous_const
  have h₃ := rd_cont Q C continuous_snd continuous_const
  exact h₁.add ((h₂.add h₃).div_const 100)

theorem optimum_exists (N : Law G) : ∃ X Y : Law G, X.optimum Y N := by
  have h := (lawCompact (ω := G)).prod (lawCompact (ω := G))
  obtain ⟨z,_,hm⟩ := h.exists_isMinOn
    ⟨(N,N),Set.mem_univ _,Set.mem_univ _⟩ (objective_cont N).continuousOn
  refine ⟨z.1,z.2,?_⟩
  intro X Y
  change objective N z ≤ objective N (X,Y)
  exact hm (show (X,Y) ∈ Set.univ ×ˢ Set.univ from ⟨Set.mem_univ _,Set.mem_univ _⟩)

end Law
end Cyclic

end

/-! ## 31. The entropy estimates on dyadic blocks -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Mix
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

def steps : ℕ → ℕ
  | 0 => 0
  | n+1 => steps n + steps n + 1

theorem steps_eq (k : ℕ) : (steps k:ℝ)+1 = 2^k := by
  induction k with
  | zero => norm_num [steps]
  | succ k ih =>
    rw [steps,pow_succ]
    push_cast
    linarith only [ih]

theorem dyad (s : ℕ) : ∃ k : ℕ, (s:ℝ)+10 ≤ 2^k ∧ (2:ℝ)^k ≤ 2*((s:ℝ)+10) := by
  have hex : ∃ k : ℕ, (s:ℝ)+10 ≤ 2^k :=
    ⟨s+10,by have h := Law.two_power_bound (s+10); push_cast at h; linarith⟩
  let k := Nat.find hex
  have hk : (s:ℝ)+10 ≤ 2^k := Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  have ht : k ≠ 0 := by
    intro h
    rw [h,pow_zero] at hk
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hlt : k-1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos
  have hm := lt_of_not_ge (Nat.find_min hex hlt)
  have he : (2:ℝ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]
  linarith only [he,hm]

variable (X Y N : Law G)

theorem loss_bound (h : X.optimum Y N) (k : ℕ) :
    loss X (steps k) + loss Y (steps k) + 200*X.rd Y ≤
    (51/50)^k * (200*X.rd Y) := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    rw [steps,pow_succ]
    linarith only [two_loss X Y N h (steps k),ih]

theorem loss_figure (h : X.optimum Y N) {k j : ℕ} (hj : j ≤ 10)
    {t : ℝ} (hh : (2:ℝ)^k ≤ 2*t) :
    loss X (steps (k*j)) ≤ 400*t*X.rd Y := by
  have h1 : (51/50:ℝ)^j ≤ 2 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 51/50) hj).trans (by norm_num)
  have h2 : (51/50:ℝ)^(k*j) ≤ 2*t := by
    rw [Nat.mul_comm,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h1 k).trans hh
  have hd := X.rd_nonneg Y
  have hi := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 200) hd)
  linarith only [hd,hi,loss_bound X Y N h (k*j),loss_pos Y (steps (k*j))]

theorem inc_figure (h : X.optimum Y N) {k j : ℕ} (hj : j ≤ 10) (hj' : 0 < j)
    {t : ℝ} (ht : 10 ≤ t) (hl : t ≤ 2^k) (hh : (2:ℝ)^k ≤ 2*t) :
    t^j * (ladder X (steps (k*j))).inc X ≤ 800*t*X.rd Y := by
  let n := steps (k*j)
  have ht0 : 0 ≤ t := by linarith
  have h₁ : t^j ≤ (n:ℝ)+1 := by
    dsimp only [n]
    rw [steps_eq,pow_mul]
    exact pow_le_pow_left₀ ht0 hl _
  have h₂ : 10 ≤ t^j := by
    apply ht.trans
    simpa using pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 1 ≤ j from hj')
  have h₃ : t^j ≤ 2*(n:ℝ) := by linarith only [h₁,h₂]
  have h₄ := mul_le_mul_of_nonneg_right h₃ ((ladder X n).inc_pos X)
  have h₅ : loss X n ≤ 400*t*X.rd Y := loss_figure X Y N h hj hh
  change t^j * (ladder X n).inc X ≤ _
  linarith only [h₄,h₅,loss_inc X n]

end Mix
end Cyclic

end

/-! ## 32. Finding a pair of noise and mask laws -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Mix
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

variable (X Y N : Law G)

theorem sym_cost (P : Law G) : (X.dif X).cost P ≤ X.cost P.opp := by
  have h := X.diminish X.opp P.opp
  rw [← Law.cost_opp (X.dif X) P,Law.opp_dif]
  exact h

theorem sym_rd : (X.dif X).rd X ≤ 3 * X.rd Y := by
  have h1 := X.diminish X.opp X.opp
  have h2 := X.rd_triangle Y X
  rw [Law.rd_swap Y X, Law.rd_self] at h2
  change (X.dif X).cost X.opp ≤ X.cost X.opp at h1
  have h3 : (X.dif X).rd X = (X.dif X).cost X.opp + ((X.dif X).H - X.H)/2 := by
    unfold Law.rd Law.dif Law.cost
    ring
  have h4 : X.cost X.opp = (X.dif X).H-X.H := rfl
  linarith only [h1,h2,h3,h4]

theorem near_ladder (n : ℕ) :
    (ladder X n).avg (fun p => p.rd (X.dif X)) ≤
    (ladder X n).inc X + loss X n/2 + 3*X.rd Y := by
  let A := ladder X n
  have e (p : Law G) : p.rd X = X.cost p.opp + (X.H - p.H)/2 := by
    rw [Law.rd,Law.dif_H,Law.dif,Law.cost]
    ring
  have h := A.avg_le (fun p => p.rd_triangle X (X.dif X))
  simp only [e,avg_add,avg_const,avg_div,avg_sub] at h
  rw [inc_avg,loss]
  apply le_trans h
  apply add_le_add le_rfl
  rw [Law.rd_swap]
  exact sym_rd X Y

def score (Z : Law G) (t : ℝ) (p M : Law G) :=
  p.rd Z + t^3 * (Z.cost M + M.cost p.opp)

theorem score_estimate (t : ℝ) (ht : 10 ≤ t) (n m : ℕ) :
    (ladder X n).avg (fun p => (ladder X m).avg (score (X.dif X) t p)) ≤
    (ladder X n).inc X + loss X n/2 + 3*X.rd Y +
       t^3 * ((ladder X m).inc X + ((m:ℝ)+1)*(ladder X n).inc X) := by
  have ht0 : 0 ≤ t := by linarith
  have h0 : (ladder X m).avg (fun u => (X.dif X).cost u) ≤ (ladder X m).inc X := by
    rw [inc_avg]
    exact avg_le _ (fun z => sym_cost X z)
  have h (p : Law G) : (ladder X m).avg (score (X.dif X) t p)
        ≤ p.rd (X.dif X) + t^3 * ((ladder X m).inc X + ((m:ℝ)+1)*X.cost p.opp) := by
    unfold score
    rw [avg_add,avg_const,avg_smul,avg_add]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0 _)
    exact add_le_add h0 (mask_grow X p m)
  apply ((ladder X n).avg_le h).trans
  rw [avg_add,avg_smul,avg_add,avg_const,avg_smul,← inc_avg]
  exact add_le_add (near_ladder X Y n) le_rfl

theorem average_bound (h : X.optimum Y N) (k : ℕ) (t : ℝ)
    (ht : 10 ≤ t) (hl : t ≤ 2^k) (hh : (2:ℝ)^k ≤ 2*t) :
    (ladder X (steps (k*10))).avg
      (fun p => (ladder X (steps (k*4))).avg (score (X.dif X) t p)) ≤
      14603*t*X.rd Y := by
  let n := steps (k*10)
  let m := steps (k*4)
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hm : (m:ℝ)+1 ≤ 16*t^4 := by
    rw [show (m:ℝ)+1 = 2^(k*4) from steps_eq _,pow_mul]
    apply le_trans (pow_le_pow_left₀ (by positivity) hh 4)
    rw [mul_pow]
    norm_num
  have h1 : loss X n ≤ 400*t*X.rd Y := loss_figure X Y N h (j:=10) le_rfl hh
  have h2 : t^10*(ladder X n).inc X ≤ 800*t*X.rd Y :=
    inc_figure X Y N h (j:=10) le_rfl (by decide) ht hl hh
  have h3 : t^4*(ladder X m).inc X ≤ 800*t*X.rd Y :=
    inc_figure X Y N h (j:=4) (by decide) (by decide) ht hl hh
  have h4 : (ladder X n).inc X ≤ 800*t*X.rd Y := by
    apply le_trans _ h2
    exact le_mul_of_one_le_left (inc_pos _ _) (one_le_pow₀ ht1)
  have h5 : t^3 * (ladder X m).inc X ≤ 800*t*X.rd Y :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 (by decide : 3 ≤ 4)) (inc_pos _ _)).trans h3
  have h6 : t^3 * ((m:ℝ)+1) ≤ 16*t^10 := by
    calc
      _ ≤ t^3 * (16*t^4) := mul_le_mul_of_nonneg_left hm (pow_nonneg ht0 _)
      _ = 16*t^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by decide)) (by norm_num)
  have h7 := mul_le_mul_of_nonneg_right h6 ((ladder X n).inc_pos X)
  have h8 := le_mul_of_one_le_left (X.rd_nonneg Y) ht1
  apply le_trans (score_estimate X Y t ht n m)
  linarith only [h1,h2,h4,h5,h7,h8]

end Mix
end Cyclic

end

/-! ## 33. The uniform noisy subgroup theorem -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Mix
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

variable (X Y N : Law G)

theorem supplier (h : X.optimum Y N) (L : ℝ) (hL : 14603*X.rd Y < L) :
    (X.dif X).supply L := by
  refine ⟨X.opp_dif X,?_⟩
  intro s
  let t := (s:ℝ)+10
  have ht : 10 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ht0 : 0 < t := by linarith
  obtain ⟨k,hl,hh⟩ := dyad s
  have ha := average_bound X Y N h k t ht hl hh
  have hb : 14603*t*X.rd Y < t*L := by
    linarith only [mul_lt_mul_of_pos_left hL ht0]
  obtain ⟨P,hP⟩ := avg_lt _ (ha.trans_lt hb)
  obtain ⟨M,hM⟩ := avg_lt _ hP
  unfold score at hM
  have hp := (X.dif X).cost_nonneg M
  have hm := M.cost_nonneg P.opp
  refine ⟨P,?_,M,?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht0.le 3) (add_nonneg hp hm))).trans hM.le
  · change _ ≤ L/t^2
    rw [le_div_iff₀ (pow_pos ht0 2)]
    apply le_of_mul_le_mul_left _ ht0
    linarith only [hM,P.rd_nonneg (X.dif X)]

theorem comparison (h : X.optimum Y N) :
    X.rd Y ≤ (102/100)*N.rd N ∧ N.rd (X.dif X) ≤ 106*N.rd N := by
  have he := h N N
  have h1 := X.rd_nonneg N
  have h2 := Y.rd_nonneg N
  have h3 := X.rd_nonneg Y
  have h4 : X.rd Y ≤ (102/100)*N.rd N := by linarith only [he,h1,h2]
  have h5 : N.rd X ≤ 102*N.rd N := by rw [Law.rd_swap]; linarith only [he,h2,h3]
  have h6 := N.rd_triangle X (X.dif X)
  rw [Law.rd_swap X (X.dif X)] at h6
  exact ⟨h4,by linarith only [h4,h5,h6,sym_rd X Y,N.rd_nonneg N]⟩

end Mix

theorem noisy_cover {G ι : Type} [Fintype G] [AddCommGroup G] [Fintype ι]
    (p : Law ι) (U : ι → AddSubgroup G) (N : Law G) :
    let μ := p.bind (Law.haar ∘ U)
    let L := 1 + N.rd N + N.cost μ
    ∃ W : AddSubgroup G, N.cost (Law.haar W) ≤ 40000040000 * L ∧
      Real.exp (-(200000000000 * L)) ≤ p.coverage U W := by
  let μ := p.bind (Law.haar ∘ U)
  let L := 1 + N.rd N + N.cost μ
  obtain ⟨X,Y,h⟩ := N.optimum_exists
  obtain ⟨h1,h2⟩ := Mix.comparison X Y N h
  have hs := N.rd_nonneg N
  have hc := N.cost_nonneg μ
  have l1 : 1 ≤ 20000*L := by unfold L; linarith only [hs,hc]
  have l2 : 14603*X.rd Y < 20000*L := by unfold L; linarith only [h1,hs,hc]
  have l3 : N.rd (X.dif X) ≤ 20000*L := by unfold L; linarith only [h2,hs,hc]
  have l4 : N.rd N ≤ 20000*L := by unfold L; linarith only [hs,hc]
  have l5 : N.cost μ ≤ 20000*L := by unfold L; linarith only [hs,hc]
  obtain ⟨W,hW,hW'⟩ := Law.noisy_of_supply p U N (X.dif X) (20000*L)
    l1 (Mix.supplier X Y N h _ l2) l3 l4 l5
  refine ⟨W,?_,?_⟩
  · change _ ≤ 40000040000*L
    linarith only [hW]
  · rw [show 10000000*(20000*L) = 200000000000*L by ring] at hW'
    exact hW'

end Cyclic

end

/-! ## 34. A pointwise estimate for translated products of character sums -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic
namespace Fourier
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

abbrev Char (G : Type) [AddCommGroup G] := AddChar G ℂ

theorem dot (a b : Char G) :
    ∑ x, a x * conj (b x) = if a=b then (Fintype.card G:ℂ) else 0 := by
  simpa only [AddChar.sub_apply, AddChar.map_neg_eq_conj, sub_eq_zero] using
    (a-b).sum_eq_ite

theorem sqsum {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (a i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a

theorem norm_square (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

def poly (S : Finset (Char G)) (c : Char G → ℂ) (x : G) :=
  ∑ a ∈ S, c a * a x

variable (S : Finset (Char G)) (c : Char G → ℂ)

omit [Fintype G] in
theorem expand (x : G) :
    (↑(‖poly S c x‖^2) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, (c a * conj (c b)) * (a x * conj (b x)) := by
  rw [norm_square,poly,map_sum,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [map_mul]
  ring

theorem parseval :
    ∑ x, ‖poly S c x‖^2 = (Fintype.card G:ℝ) * ∑ a ∈ S, ‖c a‖^2 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [expand]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  simp only [← mul_sum,dot,mul_ite,mul_zero]
  rw [sum_ite_eq, if_pos ha, norm_square,mul_comm]

theorem evaluate (x : G) :
    (Fintype.card G:ℝ) * ‖poly S c x‖^2 ≤ (S.card:ℝ) * ∑ y, ‖poly S c y‖^2 := by
  rw [parseval,mul_left_comm (S.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : ‖poly S c x‖ ≤ ∑ a ∈ S, ‖c a‖ := by
    simpa only [poly,norm_mul,AddChar.norm_apply,mul_one] using
      norm_sum_le S (fun a : Char G => c a * a x)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sqsum S _)

omit [Fintype G] in
theorem regroup {ι : Type} (I : Finset ι) (χ : ι → Char G) (v : ι → ℂ)
    (h : ∀ i ∈ I, χ i ∈ S) (x : G) :
    (∑ i ∈ I, v i * χ i x) =
      poly S (fun a => ∑ i ∈ I with χ i = a, v i) x := by
  rw [← sum_fiberwise_of_maps_to h (fun i => v i * χ i x),poly]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

def signal (S : Finset (Char G)) (x : G) := ∑ a ∈ S, a x
def power (S : Finset (Char G)) (x : G) := ‖signal S x‖^2

theorem total_power : ∑ x, power S x = (Fintype.card G:ℝ)*S.card := by
  simpa [poly,power,signal] using parseval S (fun _ => 1)

omit [Fintype G] in
theorem power_nonneg (x : G) : 0 ≤ power S x := sq_nonneg _

theorem power_bound (x : G) : power S x ≤ (S.card:ℝ)^2 := by
  have h : ‖signal S x‖ ≤ (S.card:ℝ) := by
    simpa [signal] using norm_sum_le S (fun a : Char G => a x)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

omit [Fintype G] in
@[simp] theorem power_zero : power S 0 = (S.card:ℝ)^2 := by
  simp [power,signal]

omit [Fintype G] in
theorem multiply_signals (t : G) :
    ∃ v : Char G → ℂ, ∀ x, signal S x * signal S (x-t) = poly (S+S) v x := by
  let a := fun z : Char G × Char G => z.1 + z.2
  let c := fun z : Char G × Char G => z.2 (-t)
  have h : ∀ z ∈ S ×ˢ S, a z ∈ S+S := by
    intro z hz
    exact Finset.add_mem_add (mem_product.mp hz).1 (mem_product.mp hz).2
  refine ⟨fun w => ∑ z ∈ S ×ˢ S with a z = w, c z,?_⟩
  intro x
  rw [← regroup (S+S) (S ×ˢ S) a c h x,Finset.sum_product,signal,signal,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  dsimp only [a,c]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.add_apply]
  ring

def corr (t : G) := ∑ x, power S x * power S (x-t)
def fourth := ∑ x, (power S x)^2

theorem product_bound (t x : G) :
    (Fintype.card G:ℝ) * (power S x * power S (x-t)) ≤ ((S+S).card:ℝ) * corr S t := by
  obtain ⟨v,hv⟩ := multiply_signals S t
  have h := evaluate (S+S) v x
  simp only [← hv,norm_mul,mul_pow] at h
  exact h

theorem fourth_lower : (Fintype.card G:ℝ)*S.card^4 ≤ ((S+S).card:ℝ) * fourth S := by
  have h := product_bound S 0 0
  simp only [sub_zero,power_zero,corr] at h
  have e : fourth S = ∑ x, power S x * power S x := by simp only [fourth,sq]
  rw [e]
  linarith only [h]

theorem total_corr : ∑ t, corr S t = ((Fintype.card G:ℝ)*S.card)^2 := by
  unfold corr
  rw [sum_comm,← total_power,sq,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  exact congrArg (fun c => power S x*c) (Equiv.sum_comp (Equiv.subLeft x) (power S))

theorem corr_nonneg (t : G) : 0 ≤ corr S t :=
  sum_nonneg fun _ _ => mul_nonneg (power_nonneg S _) (power_nonneg S _)

theorem fourth_pos (h : S.Nonempty) : 0 < fourth S := by
  have hx : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr h
  apply sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨0,mem_univ _,by rw [power_zero]; positivity⟩

theorem corr_compare (t : G) :
    (Fintype.card G:ℝ) * (∑ x, (power S x)^2 * (power S (x-t))^2) ≤
      ((S+S).card:ℝ) * (corr S t)^2 := by
  rw [sq (corr S t),← mul_assoc]
  conv_rhs => rhs; unfold corr
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  have h := mul_le_mul_of_nonneg_right (product_bound S t x)
    (mul_nonneg (power_nonneg S x) (power_nonneg S (x-t)))
  linarith only [h]

end Fourier
end Cyclic

end

/-! ## 35. Entropy bounds by comparison with a reference distribution -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω : Type}
  [Fintype ω]

def weighted (v : ω → ℝ) (c : ℝ) (hc : 0 < c) (hv : ∀ x, 0 ≤ v x) (ht : ∑ x, v x = c) :
    Law ω where
  mass x := v x / c
  nn x := div_nonneg (hv x) hc.le
  total := by rw [← sum_div,ht,div_self hc.ne']

theorem H_lower (p : Law ω) {m : ℝ} (h : ∀ x, p.mass x ≤ m) :
    -Real.log m ≤ p.H := by
  apply le_avg
  exact fun x hx => neg_le_neg (Real.log_le_log hx (h x))

theorem H_rho (p q : Law ω) (B : ℝ) (hB : 0 < B)
    (h : ∀ x, p.mass x ≤ B * (q.mass x)^2) : p.H ≤ Real.log B := by
  have hd : ∀ x, 0 < p.mass x → 0 < q.mass x := by
    intro x hx
    rcases (q.nn x).eq_or_lt with he | he
    · have h' := h x
      rw [← he] at h'
      simp at h'
      exact (hx.not_ge h').elim
    · exact he
  have ha : p.avg (fun x => 2 * -Real.log (q.mass x)) ≤
      p.avg (fun x => Real.log B + -Real.log (p.mass x)) := by
    apply avg_mono
    intro x hx
    have hh := Real.log_le_log hx (h x)
    rw [Real.log_mul hB.ne' (pow_ne_zero _ (hd x hx).ne'),Real.log_pow] at hh
    norm_num at hh
    linarith
  rw [avg_smul,avg_add,avg_const] at ha
  have hh := p.H_le_cross q hd
  unfold H at *
  linarith only [hh,ha]

theorem H_weighted (p : Law ω) (v : ω → ℝ) (c B : ℝ) (hc : 0 < c)
    (hB : 0 < B) (hv : ∀ x, 0 ≤ v x) (ht : ∑ x, v x = c)
    (h : ∀ x, p.mass x ≤ B * (v x)^2) : p.H ≤ Real.log (B*c^2) := by
  apply H_rho p (weighted v c hc hv ht) _ (by positivity)
  intro x
  change p.mass x ≤ B*c^2*(v x/c)^2
  apply (h x).trans_eq
  field_simp

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem mass_dif (p q : Law G) (t : G) :
    (p.dif q).mass t = ∑ x, p.mass x * q.mass (x-t) := by
  have h := (p.dif q).avg_ite (fun x => x) t
  rw [map_id,avg_dif] at h
  rw [← h]
  change _ = p.avg (fun x => q.mass (x-t))
  apply avg_congr
  intro x _
  have he := q.avg_ite (fun y => y) (x-t)
  rw [map_id] at he
  rw [← he]
  apply avg_congr
  intro y _
  have hh : x-y=t ↔ y=x-t := by
    constructor
    · intro e; rw [← e]; abel
    · intro e; rw [e]; abel
  simp only [hh]

end Law
end Cyclic

end

/-! ## 36. The fourth-power distribution and its entropy doubling -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic
namespace Fourier
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

variable (S : Finset (Char G)) (h : S.Nonempty)
include h

omit [Fintype G] in
theorem count_pos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr h

def weight (S : Finset (Char G)) (h : S.Nonempty) : Law G :=
  Law.weighted (fun x => (power S x)^2) (fourth S) (fourth_pos S h)
    (fun _ => sq_nonneg _) rfl

theorem weight_mass (x : G) :
    (weight S h).mass x = (power S x)^2 / (fourth S) := rfl

variable (K : ℝ) (hk : 0 < K) (hd : ((S+S).card:ℝ) ≤ K*S.card)
include hd

theorem energy : (Fintype.card G:ℝ)*S.card^3 ≤ K * fourth S := by
  have he := (fourth_lower S).trans (mul_le_mul_of_nonneg_right hd (fourth_pos S h).le)
  apply le_of_mul_le_mul_right _ (count_pos S h)
  linarith only [he]

theorem weight_compare (x : G) :
    (weight S h).mass x ≤ K/((Fintype.card G:ℝ)*S.card^3) * (power S x)^2 := by
  rw [weight_mass, div_eq_mul_one_div, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hn := count_pos S h
  rw [div_le_div_iff₀ (fourth_pos S h) (by positivity),one_mul]
  exact energy S h K hd

include hk

theorem weight_small (x : G) :
    (weight S h).mass x ≤ K*S.card/Fintype.card G := by
  have hn := count_pos S h
  apply le_trans (weight_compare S h K hd x)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (power_nonneg S x) (power_bound S x) 2) (by positivity))
  apply le_of_eq
  field_simp

theorem H_base : -Real.log (K*S.card/Fintype.card G) ≤ (weight S h).H :=
  Law.H_lower _ (weight_small S h K hk hd)

theorem H_top : (weight S h).H ≤ Real.log (K*Fintype.card G/S.card) := by
  have hn := count_pos S h
  have ht := (weight S h).H_weighted (power S) ((Fintype.card G:ℝ)*S.card)
    (K/((Fintype.card G:ℝ)*S.card^3)) (by positivity) (by positivity) (power_nonneg S)
    (total_power S) (weight_compare S h K hd)
  apply ht.trans_eq
  congr 1
  field_simp

theorem difference_compare (t : G) :
    ((weight S h).dif (weight S h)).mass t ≤
      K^3/((Fintype.card G:ℝ)^3*S.card^5) * (corr S t)^2 := by
  rw [Law.mass_dif]
  have hn := count_pos S h
  let B := K/((Fintype.card G:ℝ)*S.card^3)
  have hc := (corr_compare S t).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  calc
    _ ≤ ∑ x, B * (power S x)^2 * (B * (power S (x-t))^2) := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul (weight_compare S h K hd x) (weight_compare S h K hd (x-t))
        ((weight S h).nn _) ((weight S h).nn _ |>.trans (weight_compare S h K hd x))
    _ = B^2 * ∑ x, (power S x)^2 * (power S (x-t))^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ B^2 * (K*S.card*(corr S t)^2 / Fintype.card G) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact hc
    _ = _ := by unfold B; field_simp

theorem H_difference : ((weight S h).dif (weight S h)).H ≤
    Real.log (K^3*Fintype.card G/S.card) := by
  have hn := count_pos S h
  have ht := ((weight S h).dif (weight S h)).H_weighted (corr S)
    (((Fintype.card G:ℝ)*S.card)^2) (K^3/((Fintype.card G:ℝ)^3*S.card^5))
    (by positivity) (by positivity) (corr_nonneg S) (total_corr S)
    (difference_compare S h K hk hd)
  apply ht.trans_eq
  congr 1
  field_simp

theorem rd_weight : (weight S h).rd (weight S h) ≤ 4*Real.log K := by
  have hn := count_pos S h
  have hg : 0 < (Fintype.card G:ℝ) := by positivity
  have h₁ := H_base S h K hk hd
  have h₂ := H_difference S h K hk hd
  rw [Real.log_div (by positivity) hg.ne',Real.log_mul hk.ne' hn.ne'] at h₁
  rw [Real.log_div (by positivity) hn.ne',Real.log_mul (by positivity) hg.ne',Real.log_pow] at h₂
  rw [Law.rd_self]
  norm_num at h₂
  linarith only [h₁,h₂]

end Fourier
end Cyclic

end

/-! ## 37. Fibre counts and orthogonality on subgroups -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic
namespace Fourier
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

def res (U : AddSubgroup G) (a : Char G) : Char U := a.compAddMonoidHom U.subtype
def projected (S : Finset (Char G)) (U : AddSubgroup G) := S.image (res U)
def count (S : Finset (Char G)) (U : AddSubgroup G) : ℝ := (projected S U).card
def fibre (S : Finset (Char G)) (U : AddSubgroup G) (b : Char U) :=
  S.filter (fun a => res U a = b)
def coeff (S : Finset (Char G)) (U : AddSubgroup G) (g : G) (b : Char U) :=
  ∑ a ∈ fibre S U b, a g

variable (S : Finset (Char G)) (U : AddSubgroup G)

omit [Fintype G] in
theorem count_pos_res (h : S.Nonempty) : 0 < count S U := by
  unfold count projected
  exact_mod_cast Finset.card_pos.mpr (h.image (res U))

omit [Fintype G] in
theorem count_le_fibre (b : Char U) :
    count S U * (fibre S U b).card ≤ ((S+S).card:ℝ) := by
  have hr : ∀ t, ∃ x : Char G, t ∈ projected S U → x ∈ S ∧ res U x = t := by
    intro t
    by_cases he : t ∈ projected S U
    · obtain ⟨x,hx,h'⟩ := mem_image.mp he
      exact ⟨x,fun _ => ⟨hx,h'⟩⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose r hr using hr
  let m : Char U × Char G → Char G := fun z => r z.1 + z.2
  have hm : Set.MapsTo m (↑(projected S U ×ˢ fibre S U b)) (↑(S+S)) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact add_mem_add (hr _ h₁).1 (mem_filter.mp h₂).1
  have ht : ∀ z ∈ projected S U ×ˢ fibre S U b, res U (m z) = z.1+b := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    change res U (r z.1) + res U z.2 = _
    rw [(hr _ h₁).2,(mem_filter.mp h₂).2]
  have hi : Set.InjOn m (↑(projected S U ×ˢ fibre S U b)) := by
    intro x hx y hy h
    have he : x.1 = y.1 := add_right_cancel ((ht x hx).symm.trans
      ((congrArg (res U) h).trans (ht y hy)))
    dsimp only [m] at h
    rw [he] at h
    exact Prod.ext he (add_left_cancel h)
  have hh := card_le_card_of_injOn m hm hi
  rw [card_product] at hh
  unfold count
  exact_mod_cast hh

omit [Fintype G] in
theorem count_fibres :
    ∑ b ∈ projected S U, ((fibre S U b).card : ℝ) = S.card := by
  have h : Set.MapsTo (res U) (↑S) (↑(projected S U)) :=
    fun x hx => mem_image_of_mem _ hx
  unfold fibre
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise h).symm

omit [Fintype G] in
theorem restrict_signal (g : G) (u : U) :
    signal S (g+u) = poly (projected S U) (coeff S U g) u := by
  have h : ∀ a ∈ S, res U a ∈ projected S U := fun _ ha => mem_image_of_mem _ ha
  have e := regroup (projected S U) S (res U) (fun a => a g) h u
  apply Eq.trans _ e
  simp [signal,res,AddChar.map_add_eq_mul]

theorem haar_sum (f : G → ℝ) :
    (Fintype.card U:ℝ) * (Law.haar U).avg f = ∑ u : U, f u := by
  have hc : Fintype.card U = (Law.supportSet U).card := Fintype.card_subtype _
  have hu : 0 < ((Law.supportSet U).card:ℝ) := by
    exact_mod_cast card_pos.mpr (Law.support_nonempty U)
  have hs := Finset.sum_subtype (F:=(inferInstance : Fintype U)) (p:=fun g => g ∈ U) (Law.supportSet U)
    (by simp [Law.supportSet]) f
  rw [hc,← hs,Law.avg,mul_sum]
  change _ = ∑ x ∈ univ.filter (fun g => g ∈ U), f x
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  change (↑(Law.supportSet U).card:ℝ) *
      ((if x ∈ U then (↑(Law.supportSet U).card:ℝ)⁻¹ else 0) * f x) = _
  by_cases hx : x ∈ U <;> simp [hx,hu.ne']

theorem restrict_power (g : G) :
    (Law.haar U).avg (fun u => power S (g+u)) =
      ∑ b ∈ projected S U, ‖coeff S U g b‖^2 := by
  apply mul_left_cancel₀ (show (Fintype.card U:ℝ) ≠ 0 by positivity)
  rw [haar_sum,← parseval]
  simp only [power,restrict_signal]

theorem restrict_lower (g : G) :
    power S g ≤ count S U * (Law.haar U).avg (fun u => power S (g+u)) := by
  have h := evaluate (projected S U) (coeff S U g) 0
  simp only [← restrict_signal,AddSubgroup.coe_zero,add_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card U:ℝ) by positivity)
  rw [mul_left_comm,haar_sum]
  exact h

theorem restrict_upper (g : G) :
    count S U * (Law.haar U).avg (fun u => power S (g+u)) ≤
      ((S+S).card:ℝ)*S.card := by
  rw [restrict_power, ← count_fibres S U, mul_sum,mul_sum]
  apply sum_le_sum
  intro b _
  have h : ‖coeff S U g b‖ ≤ ((fibre S U b).card:ℝ) := by
    simpa [coeff] using norm_sum_le (fibre S U b) (fun a => a g)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (show 0 ≤ count S U by unfold count; positivity)
  apply le_trans h₁
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (count_le_fibre S U b) (Nat.cast_nonneg _)

end Fourier
end Cyclic

end

/-! ## 38. Entropy after averaging on cosets -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω : Type}
  [Fintype ω]

variable (p : Law ω)

theorem avg_div (x : ℝ) (f : ω → ℝ) :
    p.avg (fun i => f i / x) = p.avg f / x := by
  simp [div_eq_mul_inv,avg_mul]

theorem avg_sq (f : ω → ℝ) : (p.avg f)^2 ≤ p.avg (fun i => (f i)^2) := by
  have h : p.avg (fun i => 2*p.avg f * f i - (p.avg f)^2) ≤ p.avg (fun i => (f i)^2) := by
    apply avg_mono
    intro i _
    linarith only [sq_nonneg (f i - p.avg f)]
  rw [avg_sub,avg_const,avg_smul] at h
  linarith only [h]

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (N : Law G) (U : AddSubgroup G)

theorem mass_haar (x : G) :
    (N.conv (haar U)).mass x = (haar U).avg fun u => N.mass (x+u) := by
  have h := (N.conv (haar U)).avg_ite (fun a => a) x
  rw [map_id,conv_comm,avg_conv] at h
  rw [conv_comm,← h]
  conv_rhs => rw [← haar_opp U,avg_opp]
  apply avg_congr
  intro u _
  have he := N.avg_ite (fun y => y) (x+ -u)
  rw [map_id] at he
  rw [← he]
  apply avg_congr
  intro y _
  have hh : u+y=x ↔ y=x+ -u := by
    constructor
    · intro e; rw [← e]; abel
    · intro e; rw [e]; abel
  simp only [hh]

theorem haar_invariant {y : G} (hy : y ∈ U) (x : G) :
    (N.conv (haar U)).mass (x+y) = (N.conv (haar U)).mass x := by
  rw [mass_haar,mass_haar]
  simp only [add_assoc]
  exact haar_shift U hy (fun a => N.mass (x+a))

theorem cost_KL : N.cost (haar U) = N.KL (N.conv (haar U)) := by
  rw [cost,KL]
  congr 1
  rw [H,avg_conv]
  apply avg_congr
  intro x _
  calc
    _ = (haar U).avg (fun _ => -Real.log ((N.conv (haar U)).mass x)) := by
      apply avg_congr
      intro y hy
      rw [haar_invariant _ U ((haar_pos U).mp hy)]
    _ = _ := by rw [avg_const]

theorem cost_ratio {r : ℝ} (hr : 0 < r) (h : ∀ x, N.mass x ≤ r*(N.conv (haar U)).mass x) :
    N.cost (haar U) ≤ Real.log r := by
  rw [cost_KL,KL,H,← avg_sub]
  apply avg_of_le
  intro x hx
  have he := hx.trans_le (h x)
  have hq := pos_of_mul_pos_right he hr.le
  have ht := Real.log_le_log hx (h x)
  rw [Real.log_mul hr.ne' hq.ne'] at ht
  linarith only [ht]

theorem absorb {V : AddSubgroup G} (h : V ≤ U) :
    (N.conv (haar V)).conv (haar U) = N.conv (haar U) := by
  rw [conv_assoc,haar_conv,sup_eq_right.mpr h]

end Law
end Cyclic

end

/-! ## 39. The cost of a subgroup measures the number of restrictions -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic
namespace Fourier
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

variable (S : Finset (Char G)) (h : S.Nonempty) (U : AddSubgroup G)
include h

theorem cost_projection_upper :
    (weight S h).cost (Law.haar U) ≤ 2*Real.log (count S U) := by
  have hq := count_pos_res S U h
  rw [show 2*Real.log (count S U) = Real.log (count S U ^ 2) by rw [Real.log_pow]; norm_num]
  apply Law.cost_ratio _ _ (by positivity)
  intro x
  rw [Law.mass_haar]
  simp only [weight_mass,Law.avg_div]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (fourth_pos S h).le
  have e := pow_le_pow_left₀ (power_nonneg S x) (restrict_lower S U x) 2
  rw [mul_pow] at e
  exact e.trans (mul_le_mul_of_nonneg_left (Law.avg_sq _ _) (sq_nonneg _))

variable (K : ℝ) (hk : 0 < K) (hd : ((S+S).card:ℝ) ≤ K*S.card)
include hd hk

theorem smoothed_bound (x : G) :
    ((weight S h).conv (Law.haar U)).mass x ≤ K^2*S.card/(Fintype.card G*count S U) := by
  have hn := count_pos S h
  have hq := count_pos_res S U h
  let C := K/((Fintype.card G:ℝ)*S.card)
  have he (y : G) : (weight S h).mass y ≤ C * power S y := by
    have hh := weight_compare S h K hd y
    rw [sq (power S y),← mul_assoc] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (power_nonneg _ _)
    apply le_trans (mul_le_mul_of_nonneg_left (power_bound S y) (by positivity))
    dsimp only [C]
    apply le_of_eq
    field_simp
  have e : (Law.haar U).avg (fun u => power S (x+u)) ≤ K*S.card*S.card/count S U := by
    rw [le_div_iff₀ hq,mul_comm]
    exact (restrict_upper S U x).trans (mul_le_mul_of_nonneg_right hd hn.le)
  rw [Law.mass_haar]
  apply le_trans ((Law.haar U).avg_mono (fun i _ => he (x+i)))
  rw [Law.avg_smul]
  apply le_trans (mul_le_mul_of_nonneg_left e (show 0 ≤ C by unfold C; positivity))
  dsimp only [C]
  apply le_of_eq
  field_simp

theorem cost_projection_lower :
    Real.log (count S U) ≤ (weight S h).cost (Law.haar U) + 3*Real.log K := by
  have hn := count_pos S h
  have hq := count_pos_res S U h
  have dg : 0 < (Fintype.card G:ℝ) := by positivity
  have e := Law.H_lower _ (smoothed_bound S h U K hk hd)
  have t := H_top S h K hk hd
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hn.ne',
      Real.log_mul dg.ne' hq.ne',Real.log_pow] at e
  rw [Real.log_div (by positivity) hn.ne',Real.log_mul hk.ne' dg.ne'] at t
  norm_num at e
  unfold Law.cost
  linarith only [e,t]

omit hk hd in
theorem cost_projection (hU : count S U ≤ K) :
    (weight S h).cost (Law.haar U) ≤ 2*Real.log K := by
  exact (cost_projection_upper S h U).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (count_pos_res S U h) hU) (by norm_num))

end Fourier
end Cyclic

end

/-! ## 40. Two observations of a common latent variable -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι κ α : Type}
  [Fintype ω] [Fintype ι] [Fintype κ] [Fintype α]

variable (p : Law ω)

theorem kH_chain (T : ω → ι) (m : ω → Law α) :
    p.kH T m = (p.map T).avg fun t => ((p.post T t).bind m).H := by
  let K := fun t => (p.post T t).bind m
  have h : (p.extend m).kernel Prod.snd (T ∘ Prod.fst) K := by
    rw [kernel_iff]
    intro f
    simp only [K,avg_extend,Function.comp_apply,avg_const,avg_bind]
    have e := p.avg_post T (fun t i => (m i).avg (f t))
    rw [avg_map] at e
    exact e.symm
  rw [kH_extend,cond_kernel _ _ _ _ h,avg_extend,avg_map]
  simp [K]

theorem three_entropy (i : ω → ι) (j : ω → κ) (a : ω → α) :
    p.ent a ≤ p.cond a i + p.cond a j - p.cond a (i ⊗ᵥ j) + p.MI i j := by
  have h := p.CMI_nonneg i j a
  unfold CMI cond at h
  rw [ent_swap p i a,ent_swap p j a,ent_swap p (i ⊗ᵥ j) a] at h
  unfold cond MI
  linarith only [h]

theorem kH_joint (i : ω → ι) (j : ω → κ) (m : ω → Law α) :
    (p.bind m).H ≤ p.kH i m + p.kH j m - p.kH (i ⊗ᵥ j) m + p.MI i j := by
  have he : (p.extend m).map Prod.snd = p.bind m := by
    apply avg_ext; intro f; simp
  have h := (p.extend m).three_entropy (i ∘ Prod.fst) (j ∘ Prod.fst) Prod.snd
  have hh : (p.extend m).MI (i ∘ Prod.fst) (j ∘ Prod.fst) = p.MI i j := by
    rw [MI_joint]
    change ((p.extend m).map ((i ⊗ᵥ j) ∘ Prod.fst)).MI Prod.fst Prod.snd = _
    rw [map_old,← MI_joint]
  rw [hh,ent,he] at h
  rw [kH_extend,kH_extend,kH_extend]
  exact h

variable {G : Type} [Fintype G] [AddCommGroup G]

variable (V : ω → AddSubgroup G) (N : Law G)

theorem kH_absorb (i : ω → ι) (P : ι → AddSubgroup G)
    (hv : ∀ x, 0 < p.mass x → V x ≤ P (i x))
    (b : ℝ) (hb : ∀ t, N.cost (haar (P t)) ≤ b) :
    p.kH i (fun x => N.conv (haar (V x))) ≤ N.H + b := by
  rw [kH_chain]
  apply avg_of_le
  intro t ht
  let q := p.post i t
  let r := q.bind (fun x => N.conv (haar (V x)))
  have e : r.conv (haar (P t)) = N.conv (haar (P t)) := by
    apply avg_ext
    intro f
    rw [avg_conv]
    dsimp only [r]
    rw [avg_bind]
    calc
      _ = q.avg (fun _ => (N.conv (haar (P t))).avg f) := by
        apply avg_congr
        intro x hx
        obtain ⟨e1,e2⟩ := p.post_support i ht hx
        have h : V x ≤ P t := e1 ▸ hv x e2
        rw [← avg_conv,absorb N _ h]
      _ = _ := q.avg_const _
  have h := r.cost_nonneg (haar (P t))
  rw [cost,e] at h
  change r.H ≤ _
  have h' := hb t
  rw [cost] at h'
  linarith only [h,h']

theorem kH_signal (i : ω → ι) :
    N.H ≤ p.kH i (fun x => N.conv (haar (V x))) := by
  apply le_trans _ (sub_nonneg.mp (p.kI_nonneg i (fun x => N.conv (haar (V x)))))
  exact p.le_avg (fun _ _ => sub_nonneg.mp (N.cost_nonneg _))

theorem noisy_mixture_cost (i : ω → ι) (j : ω → κ)
    (P : ι → AddSubgroup G) (Q : κ → AddSubgroup G)
    (hp : ∀ x, 0 < p.mass x → V x ≤ P (i x)) (hq : ∀ x, 0 < p.mass x → V x ≤ Q (j x))
    (b c : ℝ) (hb : ∀ t, N.cost (haar (P t)) ≤ b) (hc : ∀ t, N.cost (haar (Q t)) ≤ c) :
    N.cost (p.bind (haar ∘ V)) ≤ b + c + p.MI i j := by
  have e : N.conv (p.bind (haar ∘ V)) = p.bind (fun x => N.conv (haar (V x))) := by
    apply avg_ext
    intro f
    simp only [avg_conv,avg_bind,Function.comp_apply]
    rw [avg_swap]
  rw [cost,e]
  have h1 := p.kH_absorb V N i P hp b hb
  have h2 := p.kH_absorb V N j Q hq c hc
  have h3 := p.kH_signal V N (i ⊗ᵥ j)
  have h4 := p.kH_joint i j (fun x => N.conv (haar (V x)))
  linarith only [h1,h2,h3,h4]

end Law
end Cyclic

end

/-! ## 41. Conditioning independent labels on an event -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω ι κ : Type}
  [Fintype ω] [Fintype ι] [Fintype κ]

def probability (p : Law ω) (A : ω → Prop) : ℝ := p.avg (fun i => if A i then 1 else 0)
def eventVar (A : ω → Prop) (x : ω) : Bool := decide (A x)
def given (p : Law ω) (A : ω → Prop) := p.post (eventVar A) true

variable (p : Law ω) (A : ω → Prop)

theorem probability_le_one : p.probability A ≤ 1 := by
  apply avg_of_le
  intro i _
  split <;> norm_num

theorem probability_mono {A B : ω → Prop} (h : ∀ i, A i → B i) :
    p.probability A ≤ p.probability B := by
  apply avg_mono
  intro i _
  by_cases e : A i
  · simp [e,h i e]
  · rw [if_neg e]
    split <;> norm_num

theorem event_mass : (p.map (eventVar A)).mass true = p.probability A := by
  rw [← avg_ite]
  simp [eventVar,probability]

theorem given_support (h : 0 < p.probability A) {i : ω} (hi : 0 < (p.given A).mass i) :
    A i ∧ 0 < p.mass i := by
  have he := (p.event_mass A).symm ▸ h
  have e := p.post_support (eventVar A) he hi
  simpa only [eventVar,decide_eq_true_eq] using e

theorem given_mass (h : 0 < p.probability A) (i : ω) :
    (p.given A).mass i = (if A i then p.mass i else 0)/p.probability A := by
  have he : 0 < (p.map (eventVar A)).mass true := by rwa [event_mass]
  rw [given,post_mass _ _ _ he,event_mass]
  simp [eventVar]

theorem joint_given (h : 0 < p.probability A) (B : ω → Prop) :
    p.probability (fun i => A i ∧ B i) = p.probability A * (p.given A).probability B := by
  unfold probability avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have e := p.given_mass A h i
  change _ = p.probability A * ((p.given A).mass i * _)
  rw [← mul_assoc,e,mul_div_cancel₀ _ h.ne']
  by_cases ha : A i <;> simp [ha]

theorem given_KL (h : 0 < p.probability A) : (p.given A).KL p = -Real.log (p.probability A) := by
  rw [KL,H,← avg_sub]
  apply Eq.trans _ ((p.given A).avg_const _)
  apply avg_congr
  intro i hi
  obtain ⟨ha,hp⟩ := p.given_support A h hi
  rw [given_mass _ _ h,if_pos ha, Real.log_div hp.ne' h.ne']
  ring

theorem MI_le_KL (q : Law (ι × κ)) (r : Law ι) (s : Law κ)
    (h : ∀ i, 0 < q.mass i → 0 < (r.prod s).mass i) :
    q.MI Prod.fst Prod.snd ≤ q.KL (r.prod s) := by
  have hh (i : ι × κ) (hi : 0 < q.mass i) : 0 < r.mass i.1 ∧ 0 < s.mass i.2 := by
    have e := h i hi
    rw [← Prod.eta i,prod_mass] at e
    exact ⟨pos_of_mul_pos_left e (s.nn _),pos_of_mul_pos_right e (r.nn _)⟩
  have h1 : q.dominated Prod.fst r := fun i hi => (hh i hi).1
  have h2 : q.dominated Prod.snd s := fun i hi => (hh i hi).2
  have e := q.CKL_prod Prod.fst Prod.snd (fun _ => ()) r s h1 h2
  have hj : (Prod.fst ⊗ᵥ Prod.snd : ι × κ → ι × κ) = (fun x => x) := rfl
  rw [hj,CKL_expand,cond_unit,ent_id,CKL_expand,cond_unit,CKL_expand,cond_unit,CMI_unit] at e
  have ha := q.dominated_joint Prod.fst r _ (fun i => i) (map_id _).symm h1
  have hb := q.dominated_joint Prod.snd s _ (fun i => i) (map_id _).symm h2
  have he := (q.map Prod.fst).KL_nonneg r ha
  have hf := (q.map Prod.snd).KL_nonneg s hb
  rw [KL,avg_map] at he hf
  unfold KL ent at *
  linarith only [e,he,hf]

theorem given_MI (r : Law ι) (s : Law κ) (A : ι × κ → Prop) (K : ℝ)
    (hk : 0 < K) (h : 1/K ≤ (r.prod s).probability A) :
    ((r.prod s).given A).MI Prod.fst Prod.snd ≤ Real.log K := by
  have hpos := (one_div_pos.mpr hk).trans_le h
  apply le_trans (MI_le_KL _ r s (fun i hi => ((r.prod s).given_support A hpos hi).2))
  rw [given_KL _ _ hpos]
  have he := Real.log_le_log (one_div_pos.mpr hk) h
  rw [one_div,Real.log_inv] at he
  linarith

end Law
end Cyclic

end

/-! ## 42. A common subgroup on a large part of the event -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic
namespace Fourier
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem log_two {K : ℝ} (h : 2 ≤ K) : 1 ≤ 2*Real.log K := by
  have hk : 0 < K := by linarith
  have e := Real.log_le_sub_one_of_pos (one_div_pos.mpr hk)
  rw [one_div,Real.log_inv] at e
  have hi : K⁻¹ ≤ (1:ℝ)/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  linarith

theorem finite_intersection (S : Finset (Char G)) (h : S.Nonempty) (K : ℝ)
    (hk : 2 ≤ K) (hd : ((S+S).card:ℝ) ≤ K*S.card)
    (r : Law ι) (s : Law κ) (A : ι × κ → Prop)
    (he : 1/K ≤ (r.prod s).probability A)
    (P : ι → AddSubgroup G) (Q : κ → AddSubgroup G) (V : ι × κ → AddSubgroup G)
    (hp : ∀ i, count S (P i) ≤ K) (hq : ∀ j, count S (Q j) ≤ K)
    (hv : ∀ z, A z → V z ≤ P z.1 ⊓ Q z.2) :
    ∃ W : AddSubgroup G, count S W ≤ Real.exp (10^12*Real.log K) ∧
      Real.exp (-(3*10^12*Real.log K)) ≤ (r.prod s).probability (fun z => A z ∧ V z ≤ W) := by
  have hk' : 0 < K := by linarith
  let p := (r.prod s).given A
  let N := weight S h
  have lp := log_two hk
  have hpos := (one_div_pos.mpr hk').trans_le he
  have hle (x) (hx : 0 < p.mass x) : V x ≤ P x.1 ⊓ Q x.2 :=
    hv x ((r.prod s).given_support A hpos hx).1
  have hmi := Law.given_MI r s A K hk' he
  have hb := p.noisy_mixture_cost V N Prod.fst Prod.snd P Q
    (fun i hi => (hle i hi).trans inf_le_left)
    (fun i hi => (hle i hi).trans inf_le_right)
    (2*Real.log K) (2*Real.log K) (fun i => cost_projection S h (P i) K (hp i))
    (fun i => cost_projection S h (Q i) K (hq i))
  let L := 1 + N.rd N + N.cost (p.bind (Law.haar ∘ V))
  have hL : L ≤ 11*Real.log K := by
    have dd : N.rd N ≤ 4*Real.log K := rd_weight S h K hk' hd
    change p.MI Prod.fst Prod.snd ≤ Real.log K at hmi
    unfold L
    linarith only [lp,hmi,hb,dd]
  obtain ⟨W,hW,hPr⟩ := noisy_cover p V N
  change N.cost (Law.haar W) ≤ 40000040000*L at hW
  refine ⟨W,?_,?_⟩
  · have hlow : Real.log (count S W) ≤ N.cost (Law.haar W) + 3*Real.log K :=
      cost_projection_lower S h W K hk' hd
    rw [← Real.log_le_iff_le_exp (count_pos_res S W h)]
    linarith only [lp,hlow,hW,hL]
  · change Real.exp (-(200000000000*L)) ≤ p.probability (fun i => V i ≤ W) at hPr
    rw [Law.joint_given _ _ hpos]
    apply le_trans _ (mul_le_mul he hPr (Real.exp_pos _).le hpos.le)
    have e : 1/K = Real.exp (-Real.log K) := by rw [Real.exp_neg,Real.exp_log hk',one_div]
    rw [e,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [lp,hL])

end Fourier
end Cyclic

end

/-! ## 43. Encoding the level sets of rational Freiman maps -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Records
set_option autoImplicit false

variable {X ι κ A B C : Type} [Fintype X] [Fintype ι] [Fintype κ]

def levels (f : X → A) := (univ.image f).card

theorem levels_le {f : X → A} {g : X → B} (h : determines f g) :
    levels g ≤ levels f := by
  by_cases ht : Nonempty X
  · let x₀ := Classical.choice ht
    have hx (a : A) : ∃ i : X, a ∈ univ.image f → f i = a := by
      by_cases ha : a ∈ univ.image f
      · obtain ⟨i,_,hi⟩ := mem_image.mp ha
        exact ⟨i,fun _ => hi⟩
      · exact ⟨x₀,fun e => (ha e).elim⟩
    choose pick hp using hx
    apply Finset.card_le_card_of_surjOn (fun a => g (pick a))
    intro b hb
    obtain ⟨i,_,hi⟩ := mem_image.mp hb
    have hm := mem_image_of_mem f (mem_univ i)
    exact ⟨f i,hm,(h _ _ (hp _ hm)).trans hi⟩
  · have h' : IsEmpty X := not_nonempty_iff.mp ht
    simp [levels]

theorem uniform_bound (f : X → ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ x, f x < n := by
  refine ⟨(∑ i, f i)+1,Nat.succ_pos _,?_⟩
  intro x
  exact Nat.lt_succ_of_le (single_le_sum (fun y _ => Nat.zero_le (f y)) (mem_univ x))

theorem denominator (f : X → ℚ) :
    ∃ (z : X → ℤ) (D : ℚ), 0 < D ∧ ∀ x, (z x:ℚ) = f x * D := by
  let d := ∏ x, (f x).den
  have hd : 0 < d := Finset.prod_pos (fun i _ => (f i).den_pos)
  have h (x : X) : ∃ z : ℤ, (z:ℚ) = f x * d := by
    have e : (f x).den ∣ d := dvd_prod_of_mem (fun y => (f y).den) (mem_univ x)
    obtain ⟨c,hc⟩ := e
    refine ⟨(f x).num*c,?_⟩
    rw [hc,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]
  choose z hz using h
  exact ⟨z,d,by exact_mod_cast hd,hz⟩

variable [AddCommGroup A]

def additiveOn {B : Type} [AddCommGroup B] (x : X → A) (f : X → B) : Prop :=
  ∀ i j k l, x i + x j = x k + x l → f i + f j = f k + f l

theorem mod_bound (x : X → A) (f : X → ℚ) (h : additiveOn x f) :
    ∃ n : ℕ, ∀ m : ℕ, n < m → ∃ g : X → ZMod m, additiveOn x g ∧
      ∀ a b, g a = g b ↔ f a = f b := by
  obtain ⟨z,D,hd,hz⟩ := denominator f
  obtain ⟨n,_,hn⟩ := uniform_bound (fun a : X × X => (z a.2-z a.1).natAbs)
  refine ⟨n,?_⟩
  intro m hm
  refine ⟨fun i => z i,?_,?_⟩
  · intro i j k l e
    have hi : z i + z j = z k + z l := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add,Int.cast_add,hz,hz,hz,hz,← add_mul,← add_mul,h i j k l e]
    rw [← Int.cast_add,← Int.cast_add,hi]
  · intro i j
    have e : z i = z j ↔ f i = f j := by
      rw [← Int.cast_inj (α:=ℚ),hz,hz]
      exact ⟨mul_right_cancel₀ hd.ne', fun h => by rw [h]⟩
    rw [← e]
    constructor
    · intro he
      by_contra hne
      have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
      have hb := Int.natAbs_le_of_dvd_ne_zero d (sub_ne_zero.mpr (Ne.symm hne))
      rw [Int.natAbs_natCast] at hb
      exact (lt_of_lt_of_le hm hb).not_ge (hn (i,j)).le
    · exact fun he => congrArg (Int.cast (R:=ZMod m)) he

def pattern (f : X → ℚ) (a b : X) : Bool := decide (f a = f b)

theorem mod_uniform (x : X → A) :
    ∃ m : ℕ, 0 < m ∧ ∀ f : X → ℚ, additiveOn x f →
      ∃ g : X → ZMod m, additiveOn x g ∧ ∀ a b, g a = g b ↔ f a = f b := by
  have hp (s : X → X → Bool) : ∃ n : ℕ, ∀ f : X → ℚ, additiveOn x f → pattern f = s →
        ∀ m : ℕ, n < m → ∃ g : X → ZMod m, additiveOn x g ∧
          ∀ a b, g a = g b ↔ f a = f b := by
    by_cases e : ∃ a : X → ℚ, additiveOn x a ∧ pattern a = s
    · obtain ⟨a,ha,rfl⟩ := e
      obtain ⟨n,hn⟩ := mod_bound x a ha
      refine ⟨n,?_⟩
      intro f _ h m hm
      obtain ⟨g,hg,he⟩ := hn m hm
      refine ⟨g,hg,?_⟩
      intro i j
      have eq := congrFun (congrFun h i) j
      rw [he]
      simpa only [pattern,decide_eq_decide] using eq.symm
    · exact ⟨0,fun f hf hg => (e ⟨f,hf,hg⟩).elim⟩
  choose n hn using hp
  obtain ⟨m,hm,h⟩ := uniform_bound n
  exact ⟨m,hm,fun f hf => hn (pattern f) f hf rfl m (h _)⟩

end Records
end Cyclic

end

/-! ## 44. Evaluation characters on the group of modular Freiman maps -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Records
set_option autoImplicit false

variable {X ι κ A B C : Type} [Fintype X] [Fintype ι] [Fintype κ]

def paired [Add A] (x : X → A) (i : X × X) := x i.1 + x i.2

theorem size_pairs [Add A] [DecidableEq A] (x : X → A) :
    ((univ.image x) + (univ.image x)).card = levels (paired x) := by
  classical
  have e : univ.image x + univ.image x = univ.image (paired x) := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,c,hc,h⟩ := mem_add.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨(i,j),mem_univ _,h⟩
    · intro ha
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ha
      exact add_mem_add (mem_image_of_mem x (mem_univ i)) (mem_image_of_mem x (mem_univ j))
  rw [e]
  unfold levels
  congr
  exact Subsingleton.elim _ _

variable [AddCommGroup A] (x : X → A) (m : ℕ)

def charts : AddSubgroup (X → ZMod m) where
  carrier := {u | additiveOn x u}
  zero_mem' := by intro a b c d h; simp
  add_mem' := by
    intro f g hf hg a b c d h
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    have h1 := hf a b c d h
    have h2 := hg a b c d h
    rw [add_add_add_comm, h1,h2,add_add_add_comm]
  neg_mem' := by
    intro f hf a b c d h
    simp only [Pi.neg_apply,← neg_add, hf a b c d h]

def visible (q : X → B) : AddSubgroup (charts x m) where
  carrier := {u | determines q u.val}
  zero_mem' := by intro a b _; rfl
  add_mem' := by
    intro f g hf hg i j e
    exact congrArg₂ (· + ·) (hf i j e) (hg i j e)
  neg_mem' := by
    intro f hf i j e
    exact congrArg Neg.neg (hf i j e)

variable [NeZero m]

def atPoint (a : X) : Fourier.Char (charts x m) where
  toFun u := ZMod.stdAddChar (u.val a)
  map_zero_eq_one' := ZMod.stdAddChar.map_zero_eq_one
  map_add_eq_mul' u v := ZMod.stdAddChar.map_add_eq_mul (u.val a) (v.val a)

omit [Fintype X] in
theorem atPoint_additive :
    additiveOn x (atPoint x m) := by
  intro a b c d h
  ext u
  change ZMod.stdAddChar (u.val a) * ZMod.stdAddChar (u.val b) =
    ZMod.stdAddChar (u.val c) * ZMod.stdAddChar (u.val d)
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,u.property a b c d h]

def record (W : AddSubgroup (charts x m)) := Fourier.res W ∘ atPoint x m

abbrev grid := univ.image (atPoint x m)

omit [Fintype X] in
theorem record_apply (W : AddSubgroup (charts x m)) (a : X) (b : W) :
    (record x m W a) b = ZMod.stdAddChar (b.val.val a) := rfl

omit [Fintype X] in
theorem record_eq (W : AddSubgroup (charts x m)) (a b : X) :
    record x m W a = record x m W b ↔
    ∀ f : charts x m, f ∈ W → f.val a = f.val b := by
  constructor
  · intro h f hf
    have e := congrArg (fun c : Fourier.Char W => c ⟨f,hf⟩) h
    simp only [record_apply] at e
    exact ZMod.injective_stdAddChar e
  · intro h
    apply DFunLike.ext
    intro f
    rw [record_apply,record_apply,h f.val f.property]

theorem record_count (W : AddSubgroup (charts x m)) :
    Fourier.count (grid x m) W = (levels (record x m W) : ℝ) := by
  unfold Fourier.count Fourier.projected grid levels record
  rw [image_image]

theorem visible_count (q : X → B) :
    Fourier.count (grid x m) (visible x m q) ≤ (levels q : ℝ) := by
  rw [record_count]
  apply Nat.cast_le.mpr
  apply levels_le
  intro a b hab
  rw [record_eq]
  exact fun _ hf => hf a b hab

def faithful : Prop :=
  ∀ f : X → ℚ, additiveOn x f → ∃ g : X → ZMod m, additiveOn x g ∧
      ∀ a b, g a = g b ↔ f a = f b

def separates (x : X → A) :=
  ∀ a b, a ≠ b → ∃ f : X → ℚ, additiveOn x f ∧ f a ≠ f b

omit [Fintype X] in
theorem inject_points (hf : faithful x m) (hs : separates x) :
    Function.Injective (atPoint x m) := by
  intro a b h
  by_contra he
  obtain ⟨f,hf',hne⟩ := hs a b he
  obtain ⟨g,hg,h⟩ := hf f hf'
  apply hne
  apply (h a b).mp
  apply ZMod.injective_stdAddChar (N:=m)
  exact DFunLike.congr_fun ‹atPoint x m a = atPoint x m b› ⟨g,hg⟩

theorem chart_card (hf : faithful x m) (hs : separates x) :
    (grid x m).card = Fintype.card X := by
  rw [grid,card_image_of_injective _ (inject_points x m hf hs),card_univ]

theorem size_sum :
    (grid x m + grid x m).card ≤ levels (paired x) := by
  rw [grid,size_pairs]
  exact levels_le (fun i j h => atPoint_additive x m i.1 i.2 j.1 j.2 h)

omit [Fintype X] in
theorem recover {q : X → B} {v : X → C} {W : AddSubgroup (charts x m)}
    (hf : faithful x m) (hw : visible x m q ⊓ visible x m v ≤ W)
    (f : X → ℚ) (ha : additiveOn x f) (hq : determines q f) (hv : determines v f) :
    determines (record x m W) f := by
  obtain ⟨g,hg,he⟩ := hf f ha
  have h : (⟨g,hg⟩ : charts x m) ∈ W := hw
    ⟨fun i j e => (he i j).mpr (hq i j e), fun i j e => (he i j).mpr (hv i j e)⟩
  intro a b hab
  exact (he a b).mp ((record_eq x m W a b).mp hab _ h)

end Records
end Cyclic

end

/-! ## 45. Covering shared additive observations -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Records
set_option autoImplicit false

variable {X ι κ A B C : Type} [Fintype X] [Fintype ι] [Fintype κ]

variable [AddCommGroup A]

def jointly (x : X → A) (P : ι → X → B) (Q : κ → X → C)
    (E : ι × κ → Prop) (f : X → ℚ) : Prop :=
  additiveOn x f ∧ ∃ z, E z ∧ determines (P z.1) f ∧ determines (Q z.2) f

def allInfo (x : X → A) (P : ι → X → B) (Q : κ → X → C) (E : ι × κ → Prop)
    (a : X) (f : {f // jointly x P Q E f}) := f.val a

theorem shared_additive (x : X → A) (hs : separates x)
    (hn : Nonempty X) (K : ℝ) (hk : 2 ≤ K) (hd : (levels (paired x):ℝ) ≤ K*Fintype.card X)
    (r : Law ι) (s : Law κ) (E : ι × κ → Prop) (he : 1/K ≤ (r.prod s).probability E)
    (P : ι → X → B) (Q : κ → X → C) (hp : ∀ i, (levels (P i):ℝ) ≤ K)
    (hq : ∀ j, (levels (Q j):ℝ) ≤ K) :
    ∃ E' : ι × κ → Prop, (∀ z, E' z → E z) ∧
      Real.exp (-(3*10^12*Real.log K)) ≤ (r.prod s).probability E' ∧
      (levels (allInfo x P Q E'):ℝ) ≤ Real.exp (10^12*Real.log K) := by
  obtain ⟨m,hm,hf⟩ := mod_uniform x
  let : NeZero m := ⟨hm.ne'⟩
  let S := grid x m
  let P' := fun i => visible x m (P i)
  let Q' := fun j => visible x m (Q j)
  let V := fun z : ι × κ => P' z.1 ⊓ Q' z.2
  have h : S.Nonempty := by
    obtain ⟨i⟩ := hn
    exact ⟨atPoint x m i, mem_image_of_mem _ (mem_univ _)⟩
  have h0 : ((S+S).card:ℝ) ≤ K*S.card := by
    have hh : S.card = Fintype.card X := chart_card x m hf hs
    rw [hh]
    exact (Nat.cast_le.mpr (size_sum x m)).trans hd
  have h1 (i) : Fourier.count S (P' i) ≤ K := (visible_count x m (P i)).trans (hp i)
  have h2 (j) : Fourier.count S (Q' j) ≤ K := (visible_count x m (Q j)).trans (hq j)
  obtain ⟨W,hw,hb⟩ := Fourier.finite_intersection S h K hk h0 r s E he P' Q' V
    h1 h2 (fun _ _ => le_rfl)
  let E' := fun z => E z ∧ V z ≤ W
  refine ⟨E', fun _ hz => hz.1,hb,?_⟩
  have hdet : determines (record x m W) (allInfo x P Q E') := by
    intro a b hab
    funext f
    obtain ⟨ha,z,he,hp',hq'⟩ := f.property
    exact recover x m hf he.2 f.val ha hp' hq' a b hab
  have e : Fourier.count S W = (levels (record x m W):ℝ) := record_count x m W
  rw [e] at hw
  exact (Nat.cast_le.mpr (levels_le hdet)).trans hw

end Records
end Cyclic

end

/-! ## 46. The intersection theorem for rational forms -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Records
set_option autoImplicit false

variable {X ι κ A B C : Type} [Fintype X] [Fintype ι] [Fintype κ]

variable [AddCommGroup A] [Module ℚ A] (S : Finset A)

abbrev Forms (A : Type) [AddCommGroup A] [Module ℚ A] := Submodule ℚ (Module.Dual ℚ A)

def evaluation (W : Forms A) (x : S) (f : Module.Dual ℚ A) : ℚ :=
  if f ∈ W then f x.val else 0

def rangeSize (W : Forms A) : ℝ := levels (evaluation S W)

theorem form_equality {x y : S} (W : Forms A) :
    evaluation S W x = evaluation S W y ↔
      ∀ f : Module.Dual ℚ A, f ∈ W → f x.val = f y.val := by
  constructor
  · intro h f hf
    simpa only [evaluation,if_pos hf] using congrFun h f
  · intro h
    funext f
    by_cases hf : f ∈ W
    · simp [evaluation,hf,h f hf]
    · simp [evaluation,hf]

theorem additive_form (f : Module.Dual ℚ A) :
    additiveOn (fun x : S => x.val) (fun x => f x.val) := by
  intro a b c d h
  exact (map_add f _ _).symm.trans ((congrArg f h).trans (map_add f _ _))

theorem linear_separates : separates (fun x : S => x.val) := by
  intro x y h
  have hne : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun h' => h (Subtype.ext h'))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hne
  refine ⟨fun a => f a.val,additive_form S f,?_⟩
  intro e
  exact hf ((map_sub f _ _).trans (sub_eq_zero.mpr e))

variable (P : ι → Forms A) (Q : κ → Forms A)

def spanAll (E : ι × κ → Prop) : Forms A :=
  ⨆ z : {z // E z}, P z.val.1 ⊓ Q z.val.2

def equalizer (x y : A) : Forms A where
  carrier := {f | f x = f y}
  zero_mem' := rfl
  add_mem' := fun {_f _g} hf hg => congrArg₂ (· + ·) hf hg
  smul_mem' := fun a _f hf => congrArg (fun t : ℚ => a • t) hf

omit [Fintype ι] [Fintype κ] in
theorem span_determined (E : ι × κ → Prop) :
    determines (allInfo (fun a : S => a.val) (evaluation S ∘ P) (evaluation S ∘ Q) E)
      (evaluation S (spanAll P Q E)) := by
  intro a b hab
  have h : spanAll P Q E ≤ equalizer a.val b.val := by
    apply iSup_le
    intro z f hf
    let g := fun t : S => f t.val
    have hj : jointly (fun t : S => t.val) (evaluation S ∘ P) (evaluation S ∘ Q) E g := by
      refine ⟨additive_form S f,z.val,z.property,?_,?_⟩
      · intro x y he
        exact (form_equality S (P z.val.1)).mp he f hf.1
      · intro x y he
        exact (form_equality S (Q z.val.2)).mp he f hf.2
    exact congrFun hab ⟨g,hj⟩
  exact (form_equality S _).mpr (fun f hf => h hf)

end Records

open Records

theorem rational_intersection {A ι κ : Type} [AddCommGroup A] [Module ℚ A]
    [Fintype ι] [Fintype κ] [DecidableEq A] (S : Finset A) (hs : S.Nonempty)
    (K : ℝ) (hk : 2 ≤ K) (hd : ((S+S).card:ℝ) ≤ K*S.card)
    (r : Law ι) (s : Law κ) (E : ι × κ → Prop) (he : 1/K ≤ (r.prod s).probability E)
    (P : ι → Forms A) (Q : κ → Forms A)
    (hp : ∀ i, rangeSize S (P i) ≤ K) (hq : ∀ j, rangeSize S (Q j) ≤ K) :
    ∃ W : Forms A, rangeSize S W ≤ Real.exp (10^12*Real.log K) ∧
      Real.exp (-(3*10^12*Real.log K)) ≤
        (r.prod s).probability (fun z => E z ∧ P z.1 ⊓ Q z.2 ≤ W) := by
  let x := fun a : S => a.val
  have hx : univ.image x = S := by
    ext a
    exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact i.property,
      fun h => mem_image.mpr ⟨⟨a,h⟩,mem_univ _,rfl⟩⟩
  have hd' : (levels (paired x):ℝ) ≤ K*Fintype.card S := by
    rw [← size_pairs x,hx,Fintype.card_coe]
    exact hd
  obtain ⟨F,hF,hprob,hr⟩ := shared_additive x (linear_separates S)
    hs.to_subtype K hk hd' r s E he (evaluation S ∘ P) (evaluation S ∘ Q) hp hq
  refine ⟨spanAll P Q F,?_,hprob.trans ?_⟩
  · exact (Nat.cast_le.mpr (levels_le (span_determined S P Q F))).trans hr
  · apply Law.probability_mono
    exact fun z hz => ⟨hF z hz,le_iSup (fun w : {w // F w} =>
      P w.val.1 ⊓ Q w.val.2) ⟨z,hz⟩⟩

end Cyclic

end

/-! ## 47. Information of finite input channels -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β γ τ σ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype τ] [Fintype σ]

def IC (p : Law ω) (k : ω → Law α) := (p.bind k).H - p.avg (fun i => (k i).H)

variable (p : Law ω) (k : ω → Law α)

theorem extend_snd : (p.extend k).map Prod.snd = p.bind k := by
  apply avg_ext
  intro f
  simp

theorem ent_snd : (p.extend k).ent Prod.snd = (p.bind k).H :=
  congrArg H (p.extend_snd k)

theorem ent_fst : (p.extend k).ent Prod.fst = p.H := congrArg H (p.extend_fst k)

theorem IC_as_MI : p.IC k = (p.extend k).MI Prod.fst Prod.snd := by
  rw [MI_swap,MI_as_drop,p.ent_snd k]
  have he := p.cond_extend k (fun x => x)
  exact congrArg ((p.bind k).H - ·) he.symm

theorem IC_nonneg : 0 ≤ p.IC k := sub_nonneg.mpr (p.H_mix k)

theorem IC_sub : p.IC k = p.H - (p.extend k).cond Prod.fst Prod.snd := by
  rw [IC_as_MI,MI_as_drop,ent_fst]

theorem IC_le : p.IC k ≤ p.H := by
  rw [IC_sub]
  exact sub_le_self _ (cond_nonneg _ _ _)

theorem IC_chains (q : Law β) (m : ω × β → Law α) :
    (p.prod q).IC m =
      p.IC (fun i => q.bind fun j => m (i,j)) + p.avg (fun i => q.IC (fun j => m (i,j))) := by
  have e : (p.prod q).bind m = p.bind (fun i => q.bind (fun j => m (i,j))) := by
    apply avg_ext
    intro f
    simp
  unfold IC
  rw [e,avg_prod,avg_sub]
  ring

theorem IC_together (l : ω → Law β) :
    p.IC (k ⋈ᵏ l) ≤ p.IC k + p.IC l := by
  let w := p.bind (k ⋈ᵏ l)
  have h₁ : w.map Prod.fst = p.bind k := by
    apply avg_ext; intro f; simp [w,together]
  have h₂ : w.map Prod.snd = p.bind l := by
    apply avg_ext; intro f; simp [w,together]
  have h := w.subadd Prod.fst Prod.snd
  rw [show (Prod.fst ⊗ᵥ Prod.snd : α × β → α × β) = (fun i => i) from rfl,ent_id,
    ent,ent,h₁,h₂] at h
  have e : p.IC (k ⋈ᵏ l) = w.H - (p.avg (fun i => (k i).H) + p.avg (fun i => (l i).H)) := by
    unfold IC
    simp only [together,prod_H,avg_add]
    rfl
  rw [e]
  unfold IC
  linarith only [h]

theorem IC_precomp (X : ω → β) (m : β → Law α) :
    p.IC (m ∘ X) = (p.map X).IC m := by
  have he : p.bind (m ∘ X) = (p.map X).bind m := by
    apply avg_ext; intro f; simp
  rw [IC,IC,he,avg_map]
  rfl

theorem MI_coarsen {X : ω → α} {Y : ω → β} {U : ω → γ} {V : ω → σ}
    (hx : determines X U) (hy : determines Y V) :
    p.MI U V ≤ p.MI X Y := by
  rw [← CMI_unit,← CMI_unit p X Y]
  exact p.CMI_coarsen _ hx hy

theorem IC_postcomp (f : α → β) :
    p.IC (fun i => (k i).map f) ≤ p.IC k := by
  let h : ω × α → ω × β := fun a => (a.1,f a.2)
  have he : p.extend (fun i => (k i).map f) = (p.extend k).map h := by
    apply avg_ext; intro g; simp [h]
  rw [IC_as_MI,IC_as_MI,he,MI_joint ((p.extend k).map h),map_map]
  change ((p.extend k).map (Prod.fst ⊗ᵥ (f ∘ Prod.snd))).MI Prod.fst Prod.snd ≤ _
  rw [← MI_joint]
  exact MI_coarsen _ (fun _ _ e => e) (fun _ _ e => congrArg f e)

theorem IC_first (l : ω → Law β) : p.IC k ≤ p.IC (k ⋈ᵏ l) := by
  have h := p.IC_postcomp (k ⋈ᵏ l) Prod.fst
  simpa only [together,prod_fst] using h

theorem IC_second (l : ω → Law β) : p.IC l ≤ p.IC (k ⋈ᵏ l) := by
  have h := p.IC_postcomp (k ⋈ᵏ l) Prod.snd
  simpa only [together,prod_snd] using h

def productKernel (k : ω → Law α) (l : σ → Law β) (a : ω × σ) := (k a.1).prod (l a.2)

theorem IC_indep (q : Law σ) (l : σ → Law β) :
    (p.prod q).IC (productKernel k l) = p.IC k + q.IC l := by
  have e : (p.prod q).bind (productKernel k l) = (p.bind k).prod (q.bind l) := by
    apply avg_ext
    intro f
    simp only [avg_bind,avg_prod,productKernel]
    apply avg_congr
    intro i _
    rw [avg_swap]
  rw [IC,e,prod_H,IC,IC,avg_prod]
  simp only [productKernel,prod_H,avg_add,avg_const]
  ring

end Law
end Cyclic

end

/-! ## 48. Posteriors and conditionally independent resampling -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β τ σ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype τ] [Fintype σ]

variable (p : Law ω) (q : Law σ) (k : ω → Law α)

theorem mul_pos_factors {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a*b ↔ 0 < a ∧ 0 < b :=
  ⟨fun e => ⟨pos_of_mul_pos_left e hb,pos_of_mul_pos_right e ha⟩,fun h => mul_pos h.1 h.2⟩

theorem ext_pos (i : ω) (a : α) :
    0 < (p.extend k).mass (i,a) ↔ 0 < p.mass i ∧ 0 < (k i).mass a := by
  rw [mass_extend]
  exact mul_pos_factors (p.nn _) ((k i).nn _)

theorem prod_pos (i : ω) (j : σ) :
    0 < (p.prod q).mass (i,j) ↔ 0 < p.mass i ∧ 0 < q.mass j := by
  rw [prod_mass]
  exact mul_pos_factors (p.nn _) (q.nn _)

theorem bind_support (a : α) :
    0 < (p.bind k).mass a ↔ ∃ i, 0 < p.mass i ∧ 0 < (k i).mass a := by
  change 0 < ∑ i, p.mass i * (k i).mass a ↔ _
  constructor
  · intro h
    by_contra! he
    apply h.not_ge
    apply sum_nonpos
    intro i _
    rcases (p.nn i).eq_or_lt with h0|hi
    · rw [← h0,zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hi.le (he i hi)
  · rintro ⟨i,hi,ha⟩
    exact sum_pos' (fun j _ => mul_nonneg (p.nn j) ((k j).nn _))
      ⟨i,mem_univ _,mul_pos hi ha⟩

theorem map_support (f : ω → α) (a : α) :
    0 < (p.map f).mass a ↔ ∃ i, 0 < p.mass i ∧ f i = a := by
  rw [map,bind_support]
  have h (i : ω) : 0 < (pure (f i)).mass a ↔ f i = a := by
    by_cases e : f i = a <;> simp [pure,e]
  simp only [h]

def back (a : α) : Law ω := ((p.extend k).post Prod.snd a).map Prod.fst

theorem pair_back (i : ω) (a : α) :
    (p.bind k).mass a * (p.back k a).mass i = p.mass i * (k i).mass a := by
  have h := (p.extend k).post_marg Prod.fst Prod.snd i a
  rw [extend_snd,show (Prod.fst ⊗ᵥ Prod.snd : ω × α → ω × α) = (fun x => x) from rfl,
    map_id,mass_extend] at h
  exact h

theorem back_pos (i : ω) (a : α) :
    0 < (p.bind k).mass a ∧ 0 < (p.back k a).mass i ↔
      0 < p.mass i ∧ 0 < (k i).mass a := by
  rw [← mul_pos_factors ((p.bind k).nn _) ((p.back k a).nn _),pair_back]
  exact mul_pos_factors (p.nn _) ((k i).nn _)

theorem avg_back (f : ω → α → ℝ) :
    (p.bind k).avg (fun a => (p.back k a).avg fun i => f i a) =
      p.avg (fun i => (k i).avg (f i)) := by
  simp only [avg,mul_sum,← mul_assoc,pair_back]
  rw [sum_comm]

theorem back_marginal : (p.bind k).bind (p.back k) = p := by
  apply avg_ext
  intro f
  rw [avg_bind, avg_back p k (fun i _ => f i)]
  simp

theorem IC_back :
    p.IC k = p.H - (p.bind k).avg (fun a => (p.back k a).H) := by
  rw [IC_sub,chain,extend_snd]
  rfl

theorem back_prod (l : σ → Law β) (a : α) (b : β)
    (ha : 0 < (p.bind k).mass a) (hb : 0 < (q.bind l).mass b) :
    (p.prod q).back (productKernel k l) (a,b) = (p.back k a).prod (q.back l b) := by
  have e : (p.prod q).bind (productKernel k l) = (p.bind k).prod (q.bind l) := by
    apply avg_ext
    intro f
    simp only [avg_bind,avg_prod,productKernel]
    apply avg_congr
    intro i _
    rw [avg_swap]
  ext ⟨i,j⟩
  have h := (p.prod q).pair_back (productKernel k l) (i,j) (a,b)
  rw [e,prod_mass,prod_mass,productKernel,prod_mass] at h
  apply mul_left_cancel₀ (mul_pos ha hb).ne'
  rw [h,prod_mass,mul_mul_mul_comm ((p.bind k).mass _) _ _ _,pair_back,pair_back]
  ring

theorem entropy_of_back (B : ω → β) :
    (p.extend k).cond (B ∘ Prod.fst) Prod.snd =
      (p.bind k).avg (fun a => (p.back k a).ent B) := by
  rw [chain,extend_snd]
  simp only [back,ent_map]

theorem IC_determ (B : ω → β) (h : ∀ i j z, 0 < p.mass i → 0 < p.mass j →
    0 < (k i).mass z → 0 < (k j).mass z → B i = B j) :
    p.ent B ≤ p.IC k := by
  have e (z) (hz : 0 < (p.bind k).mass z) : (p.back k z).ent B = 0 := by
    let r := p.back k z
    obtain ⟨i,hi,he⟩ := (p.bind_support k z).mp hz
    have hs : r.map B = pure (B i) := by
      apply avg_ext
      intro f
      rw [avg_map,avg_pure]
      apply Eq.trans _ (r.avg_const _)
      apply avg_congr
      intro j hj
      obtain ⟨hj',hh⟩ := (p.back_pos k j z).mp ⟨hz,hj⟩
      rw [h j i z hj' hi hh he]
    change (r.map B).H = 0
    rw [hs,H,avg_pure]
    simp [pure]
  have hc := p.entropy_of_back k B
  rw [avg_congr _ e,avg_const] at hc
  have hmi := (p.extend k).MI_coarsen (X := Prod.fst) (Y := Prod.snd)
      (U := B ∘ Prod.fst) (V := Prod.snd) (fun _ _ eq => congrArg B eq) (fun _ _ eq => eq)
  rw [MI_as_drop,hc,sub_zero,← ent_map,extend_fst] at hmi
  rw [IC_as_MI]
  exact hmi

theorem bind_product (l : σ → Law β) :
    (p.prod q).bind (productKernel k l) = (p.bind k).prod (q.bind l) := by
  apply avg_ext
  intro f
  simp only [avg_bind,avg_prod,productKernel]
  apply avg_congr
  intro i _
  rw [avg_swap]

theorem IC_compose (l : α → Law β) :
    p.IC (fun i => (k i).bind l) ≤ (p.bind k).IC l := by
  have e : p.bind (fun i => (k i).bind l) = (p.bind k).bind l := by
    apply avg_ext
    intro f
    simp
  rw [IC,IC,e,avg_bind]
  exact sub_le_sub_left (p.avg_mono (fun i _ => (k i).H_mix l)) _

def refresh (B : ω → β) (i : ω) : Law β :=
  (k i).bind fun a => (p.back k a).map B

theorem IC_refresh (B : ω → β) :
    p.IC (p.refresh k B) ≤ p.ent B - (p.bind k).avg (fun a => (p.back k a).ent B) := by
  apply le_trans (p.IC_compose k (fun a => (p.back k a).map B))
  have h : (p.bind k).bind (fun a => (p.back k a).map B) = p.map B := by
    apply avg_ext
    intro f
    simp only [avg_bind,avg_map]
    simpa only [avg_const,avg_bind] using p.avg_back k (fun i _ => f (B i))
  rw [IC,h]
  exact le_rfl

theorem refresh_supported (B : ω → β) {i : ω} {b : β} (hi : 0 < p.mass i)
    (hb : 0 < (p.refresh k B i).mass b) :
    ∃ j a, 0 < p.mass j ∧ B j = b ∧ 0 < (k i).mass a ∧ 0 < (k j).mass a := by
  obtain ⟨a,ha,hb'⟩ := ((k i).bind_support (fun a => (p.back k a).map B) b).mp hb
  obtain ⟨j,hj,e⟩ := ((p.back k a).map_support B b).mp hb'
  have hz := (p.bind_support k a).mpr ⟨i,hi,ha⟩
  obtain ⟨hp,he⟩ := (p.back_pos k j a).mp ⟨hz,hj⟩
  exact ⟨j,a,hp,e,ha,he⟩

end Law
end Cyclic

end

/-! ## 49. Nested neighbourhoods and admissible observations -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic

set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α β : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β]

structure Balls (V : Type) [AddCommGroup V] where
  near : ℕ → V → Prop
  zero : ∀ t, near t 0
  inv : ∀ {t x}, near t x → near t (-x)
  mono : ∀ {s t x}, s ≤ t → near s x → near t x
  triangle : ∀ {s t x y}, near s x → near t y → near (s+t) (x+y)

namespace Balls

variable (B : Balls V)

theorem minus {s t : ℕ} {x y : V} (hx : B.near s x) (hy : B.near t y) :
    B.near (s+t) (x-y) := by rw [sub_eq_add_neg]; exact B.triangle hx (B.inv hy)

theorem join {s t : ℕ} {x y z : V} (hx : B.near s (x-y)) (hy : B.near t (y-z)) :
    B.near (s+t) (x-z) := by simpa only [sub_add_sub_cancel] using B.triangle hx hy

theorem symm {s : ℕ} {x y : V} (hx : B.near s (x-y)) :
    B.near s (y-x) := by simpa only [neg_sub] using B.inv hx

def reads (π : V →+ H) : Prop := ∀ {t x}, B.near t x → π x = 0

def record (p : Law ω) (X : ω → V) (t : ℕ) (k : ω → Law α) : Prop :=
  ∀ i j z, 0 < p.mass i → 0 < p.mass j → 0 < (k i).mass z → 0 < (k j).mass z →
    B.near t (X i - X j)

def costs (p : Law ω) (X : ω → V) (t : ℕ) : Set ℝ :=
  {y | ∃ (α : Type) (_ : Fintype α) (k : ω → Law α), B.record p X t k ∧ p.IC k = y}

def rate (p : Law ω) (X : ω → V) (t : ℕ) := sInf (B.costs p X t)

variable (p : Law ω) (X : ω → V) (t : ℕ)

theorem exact_record :
    B.record p X t (fun i => Law.pure i) := by
  intro i j z _ _ hi hj
  have he : i = z := by by_contra h; simp [Law.pure,h] at hi
  have he' : j = z := by by_contra h; simp [Law.pure,h] at hj
  rw [he,he',sub_self]
  exact B.zero _

theorem costs_nonempty : (B.costs p X t).Nonempty :=
  ⟨_,ω,inferInstance,_,B.exact_record p X t,rfl⟩

theorem costs_bdd : BddBelow (B.costs p X t) := by
  refine ⟨0,?_⟩
  rintro _ ⟨α,inst,k,_,rfl⟩
  exact p.IC_nonneg k

theorem rate_le {k : ω → Law α} (h : B.record p X t k) :
    B.rate p X t ≤ p.IC k := csInf_le (B.costs_bdd p X t) ⟨α,inferInstance,k,h,rfl⟩

theorem rate_le_H : B.rate p X t ≤ p.H :=
  (B.rate_le p X t (B.exact_record _ _ _)).trans (p.IC_le _)

theorem rate_antitone : Antitone (B.rate p X) := by
  intro t s h
  apply le_csInf (B.costs_nonempty _ _ _)
  rintro _ ⟨α,inst,k,hk,rfl⟩
  apply rate_le
  intro i j z hi hj h1 h2
  exact B.mono h (hk i j z hi hj h1 h2)

theorem record_low {r : ℝ} (hr : B.rate p X t < r) :
    ∃ (α : Type) (_ : Fintype α) (k : ω → Law α), B.record p X t k ∧ p.IC k < r := by
  obtain ⟨_,⟨a,i,k,hk,rfl⟩,he⟩ := exists_lt_of_csInf_lt (B.costs_nonempty p X t) hr
  exact ⟨a,i,k,hk,he⟩

theorem rate_hi [Fintype H] (π : V →+ H) (hp : B.reads π) :
    p.ent (π ∘ X) ≤ B.rate p X t := by
  apply le_csInf (B.costs_nonempty _ _ _)
  rintro _ ⟨α,inst,k,hk,rfl⟩
  apply p.IC_determ k
  intro i j z hi hj h1 h2
  have e := hp (hk i j z hi hj h1 h2)
  rw [map_sub,sub_eq_zero] at e
  exact e

theorem record_mono {k : ω → Law α} {s : ℕ} (h : B.record p X t k) (hs : t ≤ s) :
    B.record p X s k := fun i j z hi hj h1 h2 => B.mono hs (h i j z hi hj h1 h2)

theorem record_of_translate {k : ω → Law α} (u : V)
    (h : B.record p (fun i => X i + u) t k) : B.record p X t k := by
  intro i j z hi hj h1 h2
  simpa only [add_sub_add_right_eq_sub] using h i j z hi hj h1 h2

theorem record_congr {Y : ω → V} {k : ω → Law α} (h : B.record p X t k)
    (he : ∀ i j, Y i - Y j = X i - X j) : B.record p Y t k := by
  intro i j z hi hj h1 h2
  rw [he]
  exact h i j z hi hj h1 h2

end Balls
end Cyclic

end

/-! ## 50. The entropy triangle inequality at two scales -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ τ α β : Type}
  [Fintype ω] [Fintype σ] [Fintype τ] [Fintype α] [Fintype β]

def diff (X : ω → V) (Y : σ → V) (i : ω × σ) := X i.1 - Y i.2

variable (B : Balls V) (p : Law ω) (q : Law σ) (r : Law τ)
  (X : ω → V) (Y : σ → V) (Z : τ → V) (t s : ℕ)

theorem cost_triangle (k : ω × σ → Law α) (l : τ × σ → Law β)
    (hk : B.record (p.prod q) (diff X Y) t k)
    (hl : B.record (r.prod q) (diff Z Y) s l) :
    B.rate (p.prod r) (diff X Z) (t+s) + B.rate q Y t ≤ (p.prod q).IC k + (r.prod q).IC l := by
  let u := (p.prod r).prod q
  let a := fun z : (ω × τ) × σ => (z.1.1,z.2)
  let b := fun z : (ω × τ) × σ => (z.1.2,z.2)
  let m := (k ∘ a) ⋈ᵏ (l ∘ b)
  have ha : u.map a = p.prod q := by
    apply Law.avg_ext
    intro f
    simp [u,a]
  have hb : u.map b = r.prod q := by
    apply Law.avg_ext
    intro f
    simp [u,b]
  have he : u.IC m ≤ (p.prod q).IC k + (r.prod q).IC l := by
    have h := u.IC_together (k ∘ a) (l ∘ b)
    rw [Law.IC_precomp,Law.IC_precomp,ha,hb] at h
    exact h
  have h₁ : B.record (p.prod r) (diff X Z) (t+s) (fun i => q.bind fun j => m (i,j)) := by
    intro i j z hi hj hzi hzj
    obtain ⟨y,hy,hy'⟩ := (q.bind_support (fun d => m (i,d)) _).mp hzi
    obtain ⟨y',hy₂,hy'₂⟩ := (q.bind_support (fun d => m (j,d)) _).mp hzj
    obtain ⟨hi₁,hi₂⟩ := (p.prod_pos r _ _).mp hi
    obtain ⟨hj₁,hj₂⟩ := (p.prod_pos r _ _).mp hj
    obtain ⟨hk1,hl1⟩ := ((k (i.1,y)).prod_pos (l (i.2,y)) z.1 z.2).mp hy'
    obtain ⟨hk2,hl2⟩ := ((k (j.1,y')).prod_pos (l (j.2,y')) z.1 z.2).mp hy'₂
    have hK := hk _ _ _ ((p.prod_pos _ _ _).mpr ⟨hi₁,hy⟩) ((p.prod_pos _ _ _).mpr ⟨hj₁,hy₂⟩) hk1 hk2
    have hL := hl _ _ _ ((r.prod_pos _ _ _).mpr ⟨hi₂,hy⟩) ((r.prod_pos _ _ _).mpr ⟨hj₂,hy₂⟩) hl1 hl2
    apply Eq.mp _ (B.minus hK hL)
    congr 1
    dsimp [diff]
    abel
  have h₂ : B.rate q Y t ≤ (p.prod r).avg (fun i => q.IC fun j => m (i,j)) := by
    apply Law.le_avg
    intro i hi
    apply le_trans _ (q.IC_first (fun j => k (i.1,j)) (fun j => l (i.2,j)))
    apply rate_le
    intro y y' z hy hy' h1 h2
    have h0 := ((p.prod_pos r _ _).mp hi).1
    have hK := hk _ _ _ ((p.prod_pos _ _ _).mpr ⟨h0,hy'⟩)
      ((p.prod_pos _ _ _).mpr ⟨h0,hy⟩) h2 h1
    simpa only [diff,sub_sub_sub_cancel_left] using hK
  apply le_trans _ he
  rw [show u.IC m = _ from (p.prod r).IC_chains q m]
  exact add_le_add (B.rate_le _ _ _ h₁) h₂

theorem rate_triangle :
    B.rate (p.prod r) (diff X Z) (t+s) + B.rate q Y t ≤
      B.rate (p.prod q) (diff X Y) t + B.rate (r.prod q) (diff Z Y) s := by
  by_contra! h
  let e := (B.rate (p.prod r) (diff X Z) (t+s) + B.rate q Y t -
    (B.rate (p.prod q) (diff X Y) t + B.rate (r.prod q) (diff Z Y) s))/2
  have he : 0 < e := half_pos (sub_pos.mpr h)
  obtain ⟨α,_,k,hk,h1⟩ := B.record_low (p.prod q) (diff X Y) t (lt_add_of_pos_right _ he)
  obtain ⟨β,_,l,hl,h2⟩ := B.record_low (r.prod q) (diff Z Y) s (lt_add_of_pos_right _ he)
  have ht := B.cost_triangle p q r X Y Z t s k l hk hl
  unfold e at h1 h2
  linarith only [ht,h1,h2]

theorem rate_swap_le :
    B.rate (q.prod p) (diff Y X) t ≤ B.rate (p.prod q) (diff X Y) t := by
  have e : (q.prod p).map Prod.swap = p.prod q := by
    apply Law.avg_ext
    intro f
    simp only [Law.avg_map,Law.avg_prod,Prod.swap_prod_mk]
    rw [Law.avg_swap]
  apply le_csInf (B.costs_nonempty _ _ _)
  rintro _ ⟨α,_,k,hk,rfl⟩
  have he := (q.prod p).IC_precomp Prod.swap k
  rw [e] at he
  rw [← he]
  apply rate_le
  intro i j z hi hj h1 h2
  have h3 := (q.prod p).mass_map_pos Prod.swap hi
  have h4 := (q.prod p).mass_map_pos Prod.swap hj
  rw [e] at h3 h4
  have hg := hk _ _ z h3 h4 h1 h2
  rw [show diff Y X i - diff Y X j = -(diff X Y i.swap - diff X Y j.swap) by
    simp only [diff, Prod.fst_swap, Prod.snd_swap]; abel]
  exact B.inv hg

theorem rate_swap :
    B.rate (q.prod p) (diff Y X) t = B.rate (p.prod q) (diff X Y) t :=
  le_antisymm (B.rate_swap_le _ _ _ _ _) (B.rate_swap_le _ _ _ _ _)

end Balls
end Cyclic

end

/-! ## 51. Tensorization of the variational lower bound -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω σ α β τ : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β]

def fixed (p : Law ω) (X : ω → τ) :=
  ∀ i j, 0 < p.mass i → 0 < p.mass j → X i = X j

theorem fixed_H {p : Law ω} {X : ω → τ} (h : p.fixed X)
    (hi : Function.Injective X) : p.H = 0 := by
  obtain ⟨i,hi',_⟩ := p.low_value (fun _ => 0) 1 (by simp)
  have e : p = pure i := by
    apply avg_ext
    intro f
    rw [avg_pure]
    apply Eq.trans _ (p.avg_const _)
    exact avg_congr _ fun j hj => congrArg f (hi (h j i hj hi'))
  rw [e,H,avg_pure]
  simp [pure]

theorem left_right_H (p : Law (ω × σ)) :
    p.ent Prod.fst + p.cond Prod.snd Prod.fst = p.H := by
  have e : p.ent (Prod.snd ⊗ᵥ Prod.fst) = p.H := by
    rw [ent_swap]
    exact ent_id _
  rw [cond,e]
  ring

def slice (p : Law (ω × σ)) (i : ω) := (p.post Prod.fst i).map Prod.snd

theorem slice_fixed {H : Type} [AddCommGroup H] (p : Law (ω × σ))
    (X : ω → H) (Y : σ → H)
    (h : p.fixed (fun i => X i.1 - Y i.2)) (a : ω) (ha : 0 < (p.map Prod.fst).mass a) :
    (p.slice a).fixed Y := by
  intro i j hi hj
  obtain ⟨x,hx,rfl⟩ := ((p.post Prod.fst a).map_support Prod.snd i).mp hi
  obtain ⟨y,hy,rfl⟩ := ((p.post Prod.fst a).map_support Prod.snd j).mp hj
  obtain ⟨h₁,h₃⟩ := p.post_support Prod.fst ha hx
  obtain ⟨h₂,h₄⟩ := p.post_support Prod.fst ha hy
  have he := h x y h₃ h₄
  dsimp only at he
  rw [h₁,h₂] at he
  exact sub_right_inj.mp he

omit [Fintype ω] [Fintype σ] in
def pairRep (φ : ω × ω → α) (ψ : σ × σ → β) (x : (ω × σ) × (ω × σ)) :=
  (φ (x.1.1,x.2.1),ψ (x.1.2,x.2.2))

theorem pairRep_regular (φ : ω × ω → α) (ψ : σ × σ → β)
    (p q : Law (ω × σ)) (c a b : ℝ)
    (h : a+c*((p.map Prod.fst).H+(q.map Prod.fst).H) ≤
      ((p.map Prod.fst).prod (q.map Prod.fst)).ent φ)
    (hf : ∀ i j, 0 < (p.map Prod.fst).mass i → 0 < (q.map Prod.fst).mass j →
      b+c*((p.slice i).H+(q.slice j).H) ≤ ((p.slice i).prod (q.slice j)).ent ψ) :
    a+b+c*(p.H+q.H) ≤ (p.prod q).ent (pairRep φ ψ) := by
  let t := fun x : (ω × σ) × (ω × σ) => (x.1.1,x.2.1)
  let u := fun x : (ω × σ) × (ω × σ) => (x.1.2,x.2.2)
  let r := p.prod q
  have he : r.map t = (p.map Prod.fst).prod (q.map Prod.fst) :=
    p.independent_pair q Prod.fst Prod.fst
  have he₁ : r.ent (φ ∘ t) = ((p.map Prod.fst).prod (q.map Prod.fst)).ent φ := by
    rw [← he,ent_map]
  have he₂ : r.cond (ψ ∘ u) t = (p.map Prod.fst).avg (fun i => (q.map Prod.fst).avg
      fun j => ((p.slice i).prod (q.slice j)).ent ψ) := by
    have ht := p.kernel_prod q Prod.snd Prod.snd Prod.fst Prod.fst
    have hx := r.cond_kernel _ _ _ (r.kernel_comp _ _ _ ht ψ)
    have hr : r.cond (ψ ∘ u) t =
        r.avg (fun z => ((p.slice (t z).1).prod (q.slice (t z).2)).ent ψ) := hx
    rw [hr,← avg_map r t (fun z => ((p.slice z.1).prod (q.slice z.2)).ent ψ),he,avg_prod]
  have h' : b+c*(p.cond Prod.snd Prod.fst + q.cond Prod.snd Prod.fst) ≤ r.cond (ψ ∘ u) t := by
    rw [he₂]
    have he' := (p.map Prod.fst).avg_mono (fun i hi =>
      (q.map Prod.fst).avg_mono fun j hj => hf i j hi hj)
    rw [chain,chain]
    simpa only [avg_add,avg_const,avg_smul,slice,ent] using he'
  have hh := r.cond_le_cond (ψ ∘ u) (T := φ ∘ t) (U := t) (fun _ _ h => congrArg φ h)
  conv_rhs at hh => rw [cond,ent_swap r (ψ ∘ u),he₁]
  change _ ≤ r.ent ((φ ∘ t) ⊗ᵥ (ψ ∘ u))
  have hp : (p.map Prod.fst).H + p.cond Prod.snd Prod.fst = p.H := p.left_right_H
  have hq : (q.map Prod.fst).H + q.cond Prod.snd Prod.fst = q.H := q.left_right_H
  rw [← hp,← hq]
  linarith only [hh,h',h]

theorem pairRep_independent (φ : ω × ω → α) (ψ : σ × σ → β)
    (p q : Law ω) (r s : Law σ) :
    ((p.prod r).prod (q.prod s)).ent (pairRep φ ψ) =
      (p.prod q).ent φ + (r.prod s).ent ψ := by
  have h : ((p.prod r).prod (q.prod s)).map (pairRep φ ψ) =
      ((p.prod q).map φ).prod ((r.prod s).map ψ) := by
    apply avg_ext
    intro f
    simp only [avg_map,avg_prod,pairRep]
    apply avg_congr
    intro i _
    rw [r.avg_swap q]
  unfold ent
  rw [h,prod_H]

end Law
end Cyclic

end

/-! ## 52. Signed walks on binary trees -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α β : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β]

abbrev Tree (ω : Type) (n : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) ω (fun _ τ => τ × τ) n

instance treeFin (ω : Type) [Fintype ω] (n : ℕ) : Fintype (Tree ω n) :=
  Nat.rec (motive := fun k => Fintype (Tree ω k)) (inferInstance : Fintype ω)
    (fun i hi => @instFintypeProd (Tree ω i) (Tree ω i) hi hi) n

def powerLaw (p : Law ω) (n : ℕ) : Law (Tree ω n) :=
  Nat.rec (motive := fun k => Law (Tree ω k)) p (fun _ w => w.prod w) n

def walk (X : ω → V) (n : ℕ) : Tree ω n → V :=
  Nat.rec (motive := fun k => Tree ω k → V) X (fun _ w => diff w w) n

def report (φ : ω × ω → α) (n : ℕ) : Tree ω n × Tree ω n → Tree α n :=
  Nat.rec (motive := fun k => Tree ω k × Tree ω k → Tree α k)
    φ (fun _ f => Law.pairRep f f) n

variable (p q : Law ω) (X : ω → V) (φ : ω × ω → α)

theorem power_succ (n : ℕ) :
    powerLaw p (n+1) = (powerLaw p n).prod (powerLaw p n) := rfl

omit [Fintype ω] in
theorem walk_succ (n : ℕ) :
    walk X (n+1) = diff (walk X n) (walk X n) := rfl

omit [Fintype ω] [Fintype α] in
theorem report_succ (n : ℕ) :
    report φ (n+1) = Law.pairRep (report φ n) (report φ n) := rfl

omit [Fintype ω] in
theorem walk_map (π : V →+ H) (n : ℕ) :
    π ∘ walk X n = walk (π ∘ X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change π ∘ diff (walk X n) (walk X n) = diff (walk (π ∘ X) n) (walk (π ∘ X) n)
    rw [← ih]
    funext a
    exact map_sub _ _ _

theorem power_H (n : ℕ) : (powerLaw p n).H = 2^n * p.H := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    change ((powerLaw p n).prod (powerLaw p n)).H = _
    rw [Law.prod_H,ih,pow_succ]
    ring

theorem report_entropy (n : ℕ) :
    ((powerLaw p n).prod (powerLaw q n)).ent (report φ n) =
    2^n*(p.prod q).ent φ := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    apply Eq.trans (Law.pairRep_independent (report φ n) (report φ n)
      (powerLaw p n) (powerLaw q n) (powerLaw p n) (powerLaw q n))
    rw [ih,pow_succ]
    ring

variable {c a : ℝ}

def regular (φ : ω × ω → α) (c a : ℝ) : Prop :=
  ∀ p q : Law ω, a+c*(p.H+q.H) ≤ (p.prod q).ent φ

theorem regular_power (h : regular φ c a) (n : ℕ) :
    regular (report φ n) c (2^n*a) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact h
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*a = 2^n*a+2^n*a by rw [pow_succ]; ring]
    intro p q
    exact Law.pairRep_regular (report φ n) (report φ n) p q _ _ _
      (ih _ _) (fun _ _ _ _ => ih _ _)

theorem regular_fixed (u : ω → H) (hi : Function.Injective u)
    (h : regular φ c a) (n : ℕ) (P Q : Law (Tree ω n))
    (hx : P.fixed (walk u n)) (hy : Q.fixed (walk u n)) :
    (2^n-1)*a + c*(P.H+Q.H) ≤ (P.prod Q).ent (report φ n) := by
  induction n with
  | zero =>
    rw [Law.fixed_H hx hi, Law.fixed_H hy hi]
    simpa using (P.prod Q).ent_nonneg (report φ 0)
  | succ n ih =>
    rw [show ((2:ℝ)^(n+1)-1)*a = 2^n*a+(2^n-1)*a by rw [pow_succ]; ring]
    exact Law.pairRep_regular (report φ n) (report φ n) P Q _ _ _
      (regular_power φ h n _ _) (fun i j hi' hj' =>
        ih _ _ (Law.slice_fixed P (walk u n) (walk u n) hx i hi')
          (Law.slice_fixed Q (walk u n) (walk u n) hy j hj'))

end Balls
end Cyclic

end

/-! ## 53. Information of the resampled difference record -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α β τ σ : Type}
  [Fintype ω] [Fintype α] [Fintype β] [Fintype τ] [Fintype σ]

variable (B : Balls V)

def precise (X : ω → V) (φ : ω × ω → τ) (s : ℕ) : Prop :=
  ∀ i j, φ i = φ j → B.near s (diff X X i - diff X X j)

omit [Fintype ω] [Fintype τ] in
theorem precise_walk (X : ω → V) (φ : ω × ω → τ) (h : B.precise X φ 1) (n : ℕ) :
    B.precise (walk X n) (report φ n) (2^n) := by
  induction n with
  | zero => rw [pow_zero]; exact h
  | succ n ih =>
    change B.precise (diff (walk X n) (walk X n))
      (Law.pairRep (report φ n) (report φ n)) _
    intro i j he
    have hl := ih (i.1.1,i.2.1) (j.1.1,j.2.1) (congrArg Prod.fst he)
    have hr := ih (i.1.2,i.2.2) (j.1.2,j.2.2) (congrArg Prod.snd he)
    rw [pow_succ, Nat.mul_two]
    apply Eq.mp _ (B.minus hl hr)
    congr 1
    dsimp only [diff]
    abel

variable (p q : Law ω) (X : ω → V) (φ : ω × ω → τ)
  (k : ω → Law α) (l : ω → Law β) (t : ℕ)

theorem record_back (π : V →+ H) (hπ : B.reads π) (hk : B.record p X t k)
    {a : α} (ha : 0 < (p.bind k).mass a) : (p.back k a).fixed (π ∘ X) := by
  intro i j hi hj
  obtain ⟨hi',hia⟩ := (p.back_pos k i a).mp ⟨ha,hi⟩
  obtain ⟨hj',hja⟩ := (p.back_pos k j a).mp ⟨ha,hj⟩
  have e := hπ (hk i j a hi' hj' hia hja)
  rw [map_sub,sub_eq_zero] at e
  exact e

theorem record_pair (hk : B.record p X t k) (hl : B.record q X t l) :
    B.record (p.prod q) (diff X X) (t+t) (Law.productKernel k l) := by
  intro i j z hi hj h1 h2
  obtain ⟨hi',hi''⟩ := (p.prod_pos q _ _).mp hi
  obtain ⟨hj',hj''⟩ := (p.prod_pos q _ _).mp hj
  obtain ⟨hk1,hl1⟩ := ((k i.1).prod_pos (l i.2) _ _).mp h1
  obtain ⟨hk2,hl2⟩ := ((k j.1).prod_pos (l j.2) _ _).mp h2
  apply Eq.mp _ (B.minus (hk _ _ _ hi' hj' hk1 hk2) (hl _ _ _ hi'' hj'' hl1 hl2))
  congr 1
  dsimp only [diff]
  abel

theorem record_refresh {s : ℕ} (h : B.precise X φ s)
    (hk : B.record p X t k) (hl : B.record q X t l) :
    B.record (p.prod q) (diff X X) (s+4*t)
      ((p.prod q).refresh (Law.productKernel k l) φ) := by
  intro i j z hi hj h1 h2
  obtain ⟨i',a,hi',ei,ik,ik'⟩ := (p.prod q).refresh_supported _ _ hi h1
  obtain ⟨j',b,hj',ej,jl,jl'⟩ := (p.prod q).refresh_supported _ _ hj h2
  have hr := B.record_pair p q X k l t hk hl
  have ha := hr i i' a hi hi' ik ik'
  have hb := hr j' j b hj' hj jl' jl
  have hc := h i' j' (ei.trans ej.symm)
  exact B.mono (by omega) (B.join (B.join ha hc) hb)

omit [AddCommGroup H] in
theorem pair_information (p q : Law ω) (φ : ω × ω → τ) (k : ω → Law α) (l : ω → Law β)
    (a c : ℝ)
    (h : ∀ i j, 0 < (p.bind k).mass i → 0 < (q.bind l).mass j →
      a+c*((p.back k i).H + (q.back l j).H) ≤ ((p.back k i).prod (q.back l j)).ent φ) :
    (p.prod q).IC ((p.prod q).refresh (Law.productKernel k l) φ) ≤
      (p.prod q).ent φ - (a + c*(p.H+q.H - (p.IC k+q.IC l))) := by
  apply le_trans ((p.prod q).IC_refresh _ _)
  apply sub_le_sub_left
  rw [Law.bind_product,Law.avg_prod]
  have he := (p.bind k).avg_mono (fun i hi => (q.bind l).avg_mono
    (fun j hj => (h i j hi hj).trans_eq
      (congrArg (fun r => Law.ent r φ) (p.back_prod q k l i j hi hj).symm)))
  simp only [Law.avg_add,Law.avg_const,Law.avg_smul] at he
  rw [Law.IC_back,Law.IC_back]
  linarith only [he]

variable {c a : ℝ}

theorem record_bound (π : V →+ H) (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
    (h : B.precise X φ 1) (hr : regular φ c a)
    (n : ℕ) (k : Tree ω n → Law α) (l : Tree ω n → Law β)
    (hk : B.record (powerLaw p n) (walk X n) t k)
    (hl : B.record (powerLaw q n) (walk X n) t l) :
    B.rate ((powerLaw p n).prod (powerLaw q n)) (diff (walk X n) (walk X n)) (2^n+4*t)
      ≤ 2^n*(p.prod q).ent φ -
      ((2^n-1)*a+c*(2^n*(p.H+q.H)-((powerLaw p n).IC k + (powerLaw q n).IC l))) := by
  have hq := B.record_refresh _ _ _ _ _ _ _ (B.precise_walk _ _ h n) hk hl
  apply le_trans (B.rate_le _ _ _ hq)
  have h1 := pair_information (powerLaw p n) (powerLaw q n) (report φ n) k l ((2^n-1)*a) c
    (fun i j hi' hj' => regular_fixed φ (π ∘ X) hi hr n _ _
      (by rw [← walk_map]; exact B.record_back _ _ _ _ π hπ hk hi')
      (by rw [← walk_map]; exact B.record_back _ _ _ _ π hπ hl hj'))
  rw [report_entropy,power_H,power_H,← mul_add] at h1
  exact h1

end Balls
end Cyclic

end

/-! ## 54. The block inequality and the two-scale recurrence -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

def factor : ℝ := 501/1000

def ideal (p q : Law ω) (φ : ω × ω → α) :=
  regular φ factor ((p.prod q).ent φ - factor*(p.H+q.H))

def value (B : Balls V) (p : Law ω) (X : ω → V) (n t : ℕ) :=
  B.rate (powerLaw p n) (walk X n) t

def extra (B : Balls V) (p q : Law ω) (X : ω → V) (n t : ℕ) :=
  B.value p X n t + B.value q X n t - (p.H+q.H)

def loss₀ (p q : Law ω) (φ : ω × ω → α) := (p.prod q).ent φ - (p.H+q.H)/2

variable (B : Balls V) (p q : Law ω) (X : ω → V) (φ : ω × ω → α)
  (π : V →+ H) (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
  (h : B.precise X φ 1) (hr : ideal p q φ)

include hπ hi h hr in
theorem block (n t : ℕ) :
    B.rate ((powerLaw p n).prod (powerLaw q n)) (diff (walk X n) (walk X n)) (2^n+4*t)
     ≤ (p.prod q).ent φ + factor*B.extra p q X n t := by
  by_contra! h'
  let ε := (B.rate ((powerLaw p n).prod (powerLaw q n)) (diff (walk X n) (walk X n))
      (2^n+4*t) - ((p.prod q).ent φ + factor*B.extra p q X n t))/2
  have he : 0 < ε := half_pos (sub_pos.mpr h')
  obtain ⟨_,_,k,hk,h1⟩ := B.record_low (powerLaw p n) (walk X n) t (lt_add_of_pos_right _ he)
  obtain ⟨_,_,l,hl,h2⟩ := B.record_low (powerLaw q n) (walk X n) t (lt_add_of_pos_right _ he)
  have hh := B.record_bound p q X φ t π hπ hi h hr n k l hk hl
  unfold ε at h1 h2 he
  unfold extra value factor at h1 h2 he
  unfold factor at hh
  linarith only [he,h1,h2,hh]

theorem ent_diff [Fintype H] (f : ω → H) :
    p.ent f ≤ (p.prod q).ent (diff f f) := by
  have e : (p.prod q).map (diff f f) = (p.map f).dif (q.map f) := by
    apply Law.avg_ext
    intro g
    simp [diff]
  unfold Law.ent
  rw [e]
  exact sub_nonneg.mp ((p.map f).cost_nonneg (q.map f).opp)

theorem ent_walk [Fintype H] (f : ω → H) (hi' : Function.Injective f) (n : ℕ) :
    p.H ≤ (powerLaw p n).ent (walk f n) := by
  induction n with
  | zero => exact (p.H_map_inj f hi').symm.le
  | succ n ih => exact ih.trans (ent_diff _ _ _)

include hπ hi in
theorem value_ge [Fintype H] (n t : ℕ) : p.H ≤ B.value p X n t := by
  apply le_trans _ (B.rate_hi (powerLaw p n) (walk X n) t π hπ)
  rw [walk_map]
  exact ent_walk _ _ hi n

include hπ hi in
theorem extra_ge [Fintype H] (n t : ℕ) : 0 ≤ B.extra p q X n t :=
  sub_nonneg.mpr (add_le_add (B.value_ge p X π hπ hi _ _)
    (B.value_ge q X π hπ hi _ _))

theorem extra_anti (n : ℕ) : Antitone (B.extra p q X n) := by
  intro s t hst
  exact sub_le_sub (add_le_add (B.rate_antitone _ _ hst) (B.rate_antitone _ _ hst)) le_rfl

theorem extra_base (t : ℕ) : B.extra p q X 0 t ≤ 0 :=
  sub_nonpos.mpr (add_le_add (B.rate_le_H p X t) (B.rate_le_H q X t))

include hπ hi h hr in
theorem two_scales (n t : ℕ) :
    let v := 2^n+4*t
    B.extra p q X (n+1) (2*v) ≤
      4*loss₀ p q φ + (251/250)*B.extra p q X n t +
      (B.extra p q X n t - B.extra p q X n v) := by
  let v := 2^n+4*t
  let P := powerLaw p n
  let Q := powerLaw q n
  let F := walk X n
  have h₁ := B.rate_triangle P Q P F F F v v
  have h₂ := B.rate_triangle Q P Q F F F v v
  rw [B.rate_swap P Q F F v] at h₂
  have h₃ := B.block p q X φ π hπ hi h hr n t
  have h₄ : B.extra p q X (n+1) (2*v) =
      B.rate (P.prod P) (diff F F) (v+v) + B.rate (Q.prod Q) (diff F F) (v+v) - (p.H+q.H) := by
    rw [two_mul]
    rfl
  dsimp only
  rw [h₄]
  unfold extra value factor at h₃
  unfold extra value loss₀
  dsimp only [P,Q,F,v] at h₁ h₂
  linarith only [h₁,h₂,h₃]

include hπ hi h in
theorem loss_nonneg [Fintype H] : 0 ≤ loss₀ p q φ := by
  have h₁ : determines φ (diff (π ∘ X) (π ∘ X)) := by
    intro i j e
    have hd := hπ (h i j e)
    simp only [diff,map_sub, sub_eq_zero] at hd
    exact hd
  have h₂ := (p.prod q).ent_le h₁
  have h₃ := (ent_diff p q (π ∘ X)).trans h₂
  have h₄ := ent_diff q p (π ∘ X)
  have e : (q.prod p).ent (diff (π ∘ X) (π ∘ X)) =
      (p.prod q).ent (diff (π ∘ X) (π ∘ X)) := by
    let u := diff (π ∘ X) (π ∘ X)
    have he : (q.prod p).map u = ((p.prod q).map u).opp := by
      apply Law.avg_ext; intro f
      simp only [Law.avg_opp,Law.avg_map,Law.avg_prod,u,diff,neg_sub]
      rw [Law.avg_swap]
    rw [Law.ent,he,Law.H_opp]
    rfl
  rw [e,show q.ent (π ∘ X) = q.H from q.H_map_inj _ hi] at h₄
  rw [show p.ent (π ∘ X) = p.H from p.H_map_inj _ hi] at h₃
  unfold loss₀
  linarith only [h₂,h₃,h₄]

end Balls
end Cyclic

end

/-! ## 55. Slow information growth at polynomial resolution -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

theorem scale_choice (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (t m : ℕ) (h : m ≤ t) :
    ∃ i, t ≤ i ∧ i ≤ 5^100*t ∧ f i - f (m+4*i) ≤ f t/100 := by
  by_contra! he
  have h1 (k : ℕ) (hk : k ≤ 100) :
      ∃ i, t ≤ i ∧ i ≤ 5^k*t ∧ f i ≤ f t - (k:ℝ)*(f t/100) ∧
        (0 < k → f i < f t - (k:ℝ)*(f t/100)) := by
    induction k with
    | zero => exact ⟨t,le_rfl,by simp,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨i,hi,hi',hh,_⟩ := ih (Nat.le_of_succ_le hk)
      have hle : i ≤ 5^100*t := hi'.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le hk)))
      have hs := he i hi hle
      have hb : m+4*i ≤ 5^(k+1)*t := by
        rw [pow_succ',mul_assoc]
        omega
      have he' : f (m+4*i) < f t - ((k+1:ℕ):ℝ)*(f t/100) := by
        rw [Nat.cast_succ,add_mul,one_mul]
        linarith
      exact ⟨m+4*i,by omega,hb,he'.le,fun _ => he'⟩
  obtain ⟨i,_,_,_,h₂⟩ := h1 100 le_rfl
  have hx := h₂ (by decide)
  norm_num at hx
  linarith only [hx,hf i]

def expansion : ℕ := 2 * 5^101

variable [Fintype H]
variable (B : Balls V) (p q : Law ω) (X : ω → V) (φ : ω × ω → α)
  (π : V →+ H) (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
  (h : B.precise X φ 1) (hr : ideal p q φ)

include hπ hi h hr in
theorem slower (n : ℕ) :
    ∃ t, 2^n ≤ t ∧ t ≤ expansion^n ∧
         B.extra p q X n t + 200*loss₀ p q φ ≤ (51/50)^n*(200*loss₀ p q φ) := by
  have hn := B.loss_nonneg p q X φ π hπ hi h
  induction n with
  | zero =>
    exact ⟨1,by simp,by simp,by rw [pow_zero,one_mul]; linarith only [B.extra_base p q X 1]⟩
  | succ n ih =>
    obtain ⟨t,ht,ht',h₀⟩ := ih
    have hg := B.extra_ge p q X π hπ hi n
    obtain ⟨i,hi₁,hi₂,hh⟩ := scale_choice (B.extra p q X n) hg t (2^n) ht
    let v := 2^n+4*i
    have hv : v ≤ 5*i := by unfold v; omega
    have h₁ : 2*v ≤ expansion^(n+1) := by
      have he : v ≤ 5^(100+1)*t := by
        rw [pow_succ',mul_assoc]
        exact hv.trans (Nat.mul_le_mul_left _ hi₂)
      rw [pow_succ']
      unfold expansion
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _
        (he.trans (Nat.mul_le_mul_left _ ht'))
    refine ⟨2*v,by rw [pow_succ]; unfold v; omega,h₁,?_⟩
    have hs := B.two_scales p q X φ π hπ hi h hr n i
    have hle := B.extra_anti p q X n hi₁
    dsimp only at hs
    dsimp only [v]
    rw [pow_succ (51/50:ℝ)]
    linarith only [hs,hle,h₀,hh,hg t]

include hπ hi h hr in
theorem slow_record (n : ℕ) :
    B.value p X n (expansion^n) ≤ p.H + (51/50)^n*(200*loss₀ p q φ) := by
  obtain ⟨t,_,ht,hb⟩ := B.slower p q X φ π hπ hi h hr n
  have h₁ := B.extra_anti p q X n ht
  have h₂ := B.value_ge q X π hπ hi n (expansion^n)
  have h₃ := B.loss_nonneg p q X φ π hπ hi h
  unfold extra at h₁ hb
  linarith only [h₁,h₂,h₃,hb]

end Balls
end Cyclic

end

/-! ## 56. Minimizing the entropy of a fixed report -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α β : Type}
  [Fintype ω] [Fintype α] [Fintype β]

theorem type_nonempty (p : Law ω) : Nonempty ω := by
  obtain ⟨i,_⟩ := p.low_value (fun _ => 0) 1 (by simp)
  exact ⟨i⟩

def unif (ω : Type) [Fintype ω] [Nonempty ω] : Law ω where
  mass _ := (Fintype.card ω:ℝ)⁻¹
  nn _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem unif_positive [Nonempty ω] (x : ω) :
    0 < (unif ω).mass x := inv_pos.mpr (by positivity)

theorem unif_H (ω : Type) [Fintype ω] [Nonempty ω] :
    (unif ω).H = Real.log (Fintype.card ω) := by
  rw [H]
  change (unif ω).avg (fun _ => -Real.log ((Fintype.card ω:ℝ)⁻¹)) = _
  rw [avg_const,Real.log_inv,neg_neg]

theorem KL_unif [Nonempty ω] (p : Law ω) :
    p.KL (unif ω) = Real.log (Fintype.card ω) - p.H := by
  rw [KL]
  change p.avg (fun _ => -Real.log ((Fintype.card ω:ℝ)⁻¹)) - p.H = _
  rw [avg_const,Real.log_inv,neg_neg]

theorem H_card (p : Law ω) : p.H ≤ Real.log (Fintype.card ω) := by
  have : Nonempty ω := p.type_nonempty
  have h := p.KL_nonneg (unif ω) (fun _ _ => unif_positive _)
  rwa [KL_unif,sub_nonneg] at h

theorem ent_card (p : Law ω) (Y : ω → α) :
    p.ent Y ≤ Real.log (Fintype.card α) := (p.map Y).H_card

theorem unif_prob [Nonempty ω] (A : ω → Prop) :
    (unif ω).probability A = ((univ.filter A).card:ℝ) / Fintype.card ω := by
  unfold probability avg
  simp only [unif,← mul_sum,sum_boole,div_eq_mul_inv,mul_comm]

theorem pair_ent_cont (φ : ω × ω → α) :
    Continuous (fun z : Law ω × Law ω => (z.1.prod z.2).ent φ) := by
  apply H_comp
  intro a
  simp only [mass_map]
  apply continuous_finsetSum
  intro x _
  by_cases he : φ x=a
  · simp only [he,if_true]
    exact ((mass_cont x.1).comp continuous_fst).mul ((mass_cont x.2).comp continuous_snd) |>.congr
      fun z => (prod_mass z.1 z.2 x.1 x.2).symm
  · simp only [he,if_false]
    exact continuous_const

end Law
namespace Balls

variable {ω α : Type} [Fintype ω] [Fintype α]

theorem ideal_exists [Nonempty ω] (φ : ω × ω → α) : ∃ p q : Law ω, ideal p q φ := by
  let f := fun z : Law ω × Law ω => (z.1.prod z.2).ent φ - factor*(z.1.H+z.2.H)
  have hc : Continuous f := (Law.pair_ent_cont φ).sub
    (continuous_const.mul ((Law.H_cont Prod.fst continuous_fst).add
      (Law.H_cont Prod.snd continuous_snd)))
  have h := (Law.lawCompact (ω:=ω)).prod (Law.lawCompact (ω:=ω))
  obtain ⟨z,_,hm⟩ := h.exists_isMinOn
    ⟨(Law.unif ω,Law.unif ω),Set.mem_univ _,Set.mem_univ _⟩ hc.continuousOn
  refine ⟨z.1,z.2,?_⟩
  intro p q
  have he : f z ≤ f (p,q) :=
    hm (show (p,q) ∈ Set.univ ×ˢ Set.univ from ⟨Set.mem_univ _,Set.mem_univ _⟩)
  exact le_sub_iff_add_le.mp he

theorem base_bounds (p q : Law ω) (φ : ω × ω → α) (hr : ideal p q φ)
    (hn : 0 ≤ loss₀ p q φ) (L : ℝ) (hl : Real.log (Fintype.card α) ≤
      Real.log (Fintype.card ω) + L) :
    loss₀ p q φ ≤ L ∧ Real.log (Fintype.card ω) - p.H ≤ 1000*L := by
  have : Nonempty ω := p.type_nonempty
  have hh := hr (Law.unif ω) (Law.unif ω)
  have he := ((Law.unif ω).prod (Law.unif ω)).ent_card φ
  rw [Law.unif_H] at hh
  unfold loss₀ at *
  unfold factor at hh
  constructor <;> linarith only [p.H_card,q.H_card,he,hh,hn,hl]

end Balls
end Cyclic

end

/-! ## 57. Information of a component and transfer of events -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω σ α β : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β]

variable (p : Law ω) (q : Law σ) (m : ω × σ → Law α)

def margL (q : Law σ) (m : ω × σ → Law α) (i : ω) := q.bind fun j => m (i,j)
def margR (p : Law ω) (m : ω × σ → Law α) (j : σ) := p.bind fun i => m (i,j)

theorem low_left :
    p.IC (margL q m) =
      ((p.prod q).extend m).MI (Prod.fst ∘ Prod.fst) Prod.snd := by
  have e : ((p.prod q).extend m).map ((Prod.fst ∘ Prod.fst) ⊗ᵥ Prod.snd) = p.extend (margL q m) := by
    apply avg_ext
    intro f
    simp [margL,pair]
  rw [IC_as_MI,MI_joint ((p.prod q).extend m),e]

theorem low_right :
    q.IC (margR p m) =
      ((p.prod q).extend m).MI (Prod.snd ∘ Prod.fst) Prod.snd := by
  have e : ((p.prod q).extend m).map ((Prod.snd ∘ Prod.fst) ⊗ᵥ Prod.snd) = q.extend (margR p m) := by
    apply avg_ext
    intro f
    simp only [margR,pair,avg_map,avg_extend,avg_bind,avg_prod,Function.comp_apply]
    rw [avg_swap]
  rw [IC_as_MI,MI_joint ((p.prod q).extend m),e]

theorem share_bound :
    p.IC (margL q m) + q.IC (margR p m) ≤ (p.prod q).IC m := by
  let r := (p.prod q).extend m
  let X := (@Prod.fst ω σ) ∘ (@Prod.fst (ω × σ) α)
  let Y := (@Prod.snd ω σ) ∘ (@Prod.fst (ω × σ) α)
  have he : r.ent X + r.ent Y = r.ent Prod.fst := by
    unfold X Y r
    rw [← ent_map,← ent_map,extend_fst,ent_fst,prod_H,ent,ent,prod_fst,prod_snd]
  have h : r.cond Prod.fst Prod.snd ≤ r.cond X Prod.snd + r.cond Y Prod.snd :=
    r.cond_subadd X Y Prod.snd
  rw [low_left,low_right,IC_as_MI,MI_as_drop,MI_as_drop,MI_as_drop]
  change (r.ent X - r.cond X Prod.snd) + (r.ent Y - r.cond Y Prod.snd) ≤
    r.ent Prod.fst - r.cond Prod.fst Prod.snd
  linarith only [h,he]

theorem IC_KL (k : ω → Law α) :
    p.IC k = p.avg (fun i => (k i).KL (p.bind k)) := by
  unfold KL IC
  rw [avg_sub,H,avg_bind]

theorem dominated_response (k : ω → Law α) (i : ω) (hi : 0 < p.mass i) :
    (k i).dominated (fun x => x) (p.bind k) :=
  fun _ h => (p.bind_support k _).mpr ⟨i,hi,h⟩

theorem close_event (q : Law ω) (hq : p.dominated (fun x => x) q)
    {e : ℝ} (he : 0 < e) (h : p.KL q ≤ e^2) (A : ω → Prop) :
    p.probability A ≤ q.probability A + 2*e := by
  let f := fun i => if A i then (1:ℝ) else 0
  have h0 (i : ω) : 0 ≤ f i := by unfold f; split <;> norm_num
  have hp (i : ω) : 0 < 1+e*f i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg he.le (h0 i))
  have h1 := gibbs p q hq _ hp
  rw [avg_add,avg_const,avg_smul] at h1
  have hh : e*p.probability A - e^2 ≤ p.avg (fun i => Real.log (1+e*f i)) := by
    change e*p.avg f-e^2 ≤ _
    rw [← avg_smul,← p.avg_const (e^2),← avg_sub]
    apply avg_mono
    intro i _
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp i))
    rw [Real.log_inv] at h2
    by_cases hi : A i
    · have hf : f i = 1 := if_pos hi
      rw [hf,mul_one] at h2 ⊢
      have h3 : (1+e)⁻¹ ≤ 1-e+e^2 := by
        rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
        linarith only [pow_pos he 3]
      linarith only [h2,h3]
    · have hf : f i = 0 := if_neg hi
      rw [hf,mul_zero,add_zero,Real.log_one]
      linarith only [sq_nonneg e]
  change p.probability A ≤ q.avg f + _
  apply le_of_mul_le_mul_left _ he
  linarith only [hh,h1,h]

theorem prob_not (A : ω → Prop) :
    p.probability (fun i => ¬ A i) = 1 - p.probability A := by
  calc
    _ = p.avg (fun i => 1 - if A i then (1:ℝ) else 0) := by
      apply avg_congr
      intro i _
      by_cases he : A i <;> simp [he]
    _ = _ := by rw [avg_sub,avg_const]; rfl

theorem close_both (q : Law ω) (hq : p.dominated (fun x => x) q)
    {e : ℝ} (he : 0 < e) (h : p.KL q ≤ e^2) (A : ω → Prop) :
    q.probability A ≤ p.probability A + 2*e := by
  have ht := p.close_event q hq he h (fun i => ¬ A i)
  rw [prob_not,prob_not] at ht
  linarith

theorem many_small (f : ω → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ i, 0 < p.mass i → 0 ≤ f i) (hm : 2*p.avg f ≤ c) :
    1/2 ≤ p.probability (fun i => 0 < p.mass i ∧ f i ≤ c) := by
  let A := fun i => 0 < p.mass i ∧ f i ≤ c
  have h1 : c*p.probability (fun i => ¬ A i) ≤ p.avg f := by
    rw [probability,← avg_smul]
    apply avg_mono
    intro i hi
    split
    next hn =>
      have hh : c < f i := lt_of_not_ge (fun e => hn ⟨hi,e⟩)
      simpa only [mul_one] using hh.le
    next => rw [mul_zero]; exact h i hi
  rw [prob_not] at h1
  change 1/2 ≤ p.probability A
  apply le_of_mul_le_mul_left _ hc
  linarith only [h1,hm]

theorem selected_inputs (k : ω → Law α) (e : ℝ) (he : 0 < e)
    (h : 2 * p.IC k ≤ e^2) :
    ∃ A : ω → Prop, 1/2 ≤ p.probability A ∧
      (∀ i, A i → 0 < p.mass i) ∧
      (∀ i j, A i → A j → ∀ R : α → Prop,
        (k i).probability R ≤ (k j).probability R + 4*e) := by
  rw [IC_KL] at h
  let A := fun i => 0 < p.mass i ∧ (k i).KL (p.bind k) ≤ e^2
  have hm : 1/2 ≤ p.probability A := p.many_small _ _ (pow_pos he 2)
    (fun i hi => (k i).KL_nonneg _ (p.dominated_response k i hi)) h
  refine ⟨A,hm,fun _ hi => hi.1,?_⟩
  intro i j hi hj R
  have h1 := (k i).close_event _ (p.dominated_response k i hi.1) he hi.2 R
  have h2 := (k j).close_both _ (p.dominated_response k j hj.1) he hj.2 R
  linarith only [h1,h2]

end Law
end Cyclic

end

/-! ## 58. Extraction of a low-information input -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α : Type}
  [Fintype ω] [Fintype σ] [Fintype α]

def slot (p : Law ω) (X : ω → V) (q : Law σ) (U : σ → V) (f : σ → ω → σ) : Prop :=
  (∀ g : σ → ℝ, p.avg (fun a => q.avg fun i => g (f i a)) = q.avg g) ∧
  ((∀ i a b, U (f i a) - U (f i b) = X a - X b) ∨
   (∀ i a b, U (f i a) - U (f i b) = X b - X a))

def atSlot (q : Law σ) (f : σ → ω → σ) (k : σ → Law α) (a : ω) :=
  q.bind (fun i => k (f i a))

variable {p : Law ω} {X : ω → V} {q : Law σ} {U : σ → V} {f : σ → ω → σ}

theorem slot.fst (h : slot p X q U f) :
    slot p X (q.prod q) (diff U U) (fun i a => (f i.1 a,i.2)) := by
  constructor
  · intro g
    simp only [Law.avg_prod]
    exact h.1 (fun i => q.avg (fun j => g (i,j)))
  · rcases h.2 with he|he
    · left
      intro i a b
      simp only [diff,sub_sub_sub_cancel_right,he]
    · right
      intro i a b
      simp only [diff,sub_sub_sub_cancel_right,he]

theorem slot.snd (h : slot p X q U f) :
    slot p X (q.prod q) (diff U U) (fun i a => (i.1,f i.2 a)) := by
  constructor
  · intro g
    simp only [Law.avg_prod]
    rw [p.avg_swap q]
    exact q.avg_congr (fun i _ => h.1 (fun j => g (i,j)))
  · rcases h.2 with he|he
    · right
      intro i a b
      simp only [diff,sub_sub_sub_cancel_left,he]
    · left
      intro i a b
      simp only [diff,sub_sub_sub_cancel_left,he]

omit [Fintype ω] in
theorem at_fst (q : Law σ) (k : σ × σ → Law α) (f : σ → ω → σ) :
    atSlot (q.prod q) (fun i a => (f i.1 a,i.2)) k = atSlot q f (Law.margL q k) := by
  funext a
  apply Law.avg_ext
  intro g
  simp [atSlot,Law.margL]

omit [Fintype ω] in
theorem at_snd (q : Law σ) (k : σ × σ → Law α) (f : σ → ω → σ) :
    atSlot (q.prod q) (fun i a => (i.1,f i.2 a)) k = atSlot q f (Law.margR q k) := by
  funext a
  apply Law.avg_ext
  intro g
  simp only [atSlot,Law.margR,Law.avg_bind,Law.avg_prod]
  rw [Law.avg_swap]

theorem leaf (p : Law ω) (X : ω → V) (n : ℕ) (k : Tree ω n → Law α) :
    ∃ f : Tree ω n → ω → Tree ω n,
      slot p X (powerLaw p n) (walk X n) f ∧
      2^n * p.IC (atSlot (powerLaw p n) f k) ≤ (powerLaw p n).IC k := by
  induction n with
  | zero =>
    change ∃ f : ω → ω → ω, slot p X p X f ∧
      2^0 * p.IC (atSlot p f k) ≤ p.IC k
    let f : ω → ω → ω := fun _ a => a
    have e : atSlot p f k = k := by
      funext a
      apply Law.avg_ext
      intro g
      simp [atSlot,f]
    exact ⟨f,⟨fun g => by simp [f],Or.inl (fun _ _ _ => rfl)⟩,by rw [e,pow_zero,one_mul]⟩
  | succ n ih =>
    let r := powerLaw p n
    let w := walk X n
    let m : Tree ω n × Tree ω n → Law α := k
    have h := r.share_bound r m
    change ∃ f : Tree ω n × Tree ω n → ω → Tree ω n × Tree ω n,
      slot p X (r.prod r) (diff w w) f ∧
      2^(n+1) * p.IC (atSlot (r.prod r) f m) ≤ (r.prod r).IC m
    rcases le_total (r.IC (Law.margL r m)) (r.IC (Law.margR r m)) with hl|hr
    · obtain ⟨f,hf,hc⟩ := ih (Law.margL r m)
      refine ⟨_,hf.fst,?_⟩
      rw [at_fst,pow_succ]
      change 2^n*p.IC (atSlot r f (Law.margL r m)) ≤ r.IC (Law.margL r m) at hc
      linarith only [hc,h,hl]
    · obtain ⟨f,hf,hc⟩ := ih (Law.margR r m)
      refine ⟨_,hf.snd,?_⟩
      rw [at_snd,pow_succ]
      change 2^n*p.IC (atSlot r f (Law.margR r m)) ≤ r.IC (Law.margR r m) at hc
      linarith only [hc,h,hr]

theorem leaf_record [Fintype H] (B : Balls V) (π : V →+ H)
    (hπ : B.reads π) (p : Law ω) (X : ω → V) (hi : Function.Injective (π ∘ X))
    (n t : ℕ) (k : Tree ω (n+1) → Law α)
    (hk : B.record (powerLaw p (n+1)) (walk X (n+1)) t k) :
    ∃ f : Tree ω (n+1) → ω → Tree ω (n+1),
    slot p X (powerLaw p (n+1)) (walk X (n+1)) f ∧
    2^n * p.IC (atSlot (powerLaw p (n+1)) f k) + p.H ≤ (powerLaw p (n+1)).IC k := by
  let r := powerLaw p n
  let w := walk X n
  let m : Tree ω n × Tree ω n → Law α := k
  have h : B.record (r.prod r) (diff w w) t m := hk
  have h₂ : p.H ≤ r.avg (fun i => r.IC (fun j => m (i,j))) := by
    apply Law.le_avg
    intro i hi'
    have he : B.record r w t (fun j => m (i,j)) := by
      intro j l z hj hl hj' hl'
      have ht := h (i,l) (i,j) z ((r.prod_pos _ _ _).mpr ⟨hi',hl⟩)
        ((r.prod_pos _ _ _).mpr ⟨hi',hj⟩) hl' hj'
      simpa only [diff,sub_sub_sub_cancel_left] using ht
    exact (B.value_ge p X π hπ hi n t).trans (B.rate_le r w t he)
  obtain ⟨f,hf,hc⟩ := leaf p X n (Law.margL r m)
  refine ⟨_,hf.fst,?_⟩
  change 2^n * p.IC (atSlot (r.prod r) (fun i a => (f i.1 a,i.2)) m) + p.H ≤ (r.prod r).IC m
  rw [at_fst,Law.IC_chains]
  exact add_le_add hc h₂

variable (h : slot p X q U f)
include h

theorem slot.positive {i : σ} {a : ω} (hi : 0 < q.mass i) (ha : 0 < p.mass a) :
    0 < q.mass (f i a) := by
  let g := fun z : ω × σ => f z.2 z.1
  have e : (p.prod q).map g = q := by
    apply Law.avg_ext
    intro w
    rw [Law.avg_map,Law.avg_prod]
    exact h.1 w
  have he := (p.prod q).mass_map_pos g ((p.prod_pos q _ _).mpr ⟨ha,hi⟩)
  rw [e] at he
  exact he

end Balls
end Cyclic

end

/-! ## 59. Approximate translation inequalities on sets -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α β : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β]

def moves (B : Balls V) (p : Law ω) (X : ω → V) (v : V) (t : ℕ) (e : ℝ) : Prop :=
  ∀ A D : V → Prop, (∀ x y, A x → B.near t (y-(x+v)) → D y) →
    p.probability (A ∘ X) ≤ p.probability (D ∘ X) + e

variable {B : Balls V} {p : Law ω} {X : ω → V} {s t : ℕ} {e d : ℝ} {v w : V}

theorem moves.zero (he : 0 ≤ e) : B.moves p X 0 t e := by
  intro A D h
  apply le_add_of_le_of_nonneg _ he
  apply Law.probability_mono
  intro i hi
  exact h (X i) (X i) hi (by simpa using B.zero t)

theorem moves.step (h : B.moves p X v s e) (h' : B.moves p X w t d) :
    B.moves p X (v+w) (s+t) (e+d) := by
  intro A D hg
  let C := fun z => ∃ x, A x ∧ B.near s (z-(x+v))
  have h₁ := h A C (fun x y ha hb => ⟨x,ha,hb⟩)
  have h₂ := h' C D (by
    rintro z y ⟨x,ha,hb⟩ hc
    apply hg x y ha
    apply Eq.mp _ (B.triangle hb hc)
    congr 1
    abel)
  linarith only [h₁,h₂]

theorem moves.mono (h : B.moves p X v s e) (h₁ : s ≤ t) (h₂ : e ≤ d) :
    B.moves p X v t d := by
  intro A D hg
  exact (h A D (fun x y a b => hg x y a (B.mono h₁ b))).trans (add_le_add le_rfl h₂)

theorem moves.map {W : Type} [AddCommGroup W] {C : Balls W} (h : B.moves p X v t e)
    (f : V →+ W) (hf : ∀ x, B.near t x → C.near s (f x)) :
    C.moves p (f ∘ X) (f v) s e := by
  intro A D hg
  apply h (A ∘ f) (D ∘ f)
  intro x y ha hb
  apply hg (f x) (f y) ha
  simpa only [map_sub,map_add] using hf _ hb

theorem moves.convolve {q : Law σ} {Y : σ → V}
    (h : B.moves p X v s e) (h' : B.moves q Y w t d) :
    B.moves (p.prod q) (fun a => X a.1 + Y a.2) (v+w) (s+t) (e+d) := by
  have hx : B.moves (p.prod q) (fun a => X a.1 + Y a.2) v s e := by
    intro A D ha
    unfold Law.probability
    rw [Law.avg_prod,Law.avg_prod,Law.avg_swap p q,Law.avg_swap p q]
    have h₁ (j : σ) := h (fun z => A (z+Y j)) (fun z => D (z+Y j)) (by
      intro a b hA hB
      apply ha _ _ hA
      apply Eq.mp _ hB
      congr 1
      abel)
    have he := q.avg_mono (fun i _ => h₁ i)
    rw [Law.avg_add,Law.avg_const] at he
    exact he
  have hy : B.moves (p.prod q) (fun a => X a.1 + Y a.2) w t d := by
    intro A D ha
    unfold Law.probability
    rw [Law.avg_prod,Law.avg_prod]
    have h₁ (i : ω) := h' (fun z => A (X i+z)) (fun z => D (X i+z)) (by
      intro a b hA hB
      apply ha _ _ hA
      apply Eq.mp _ hB
      congr 1
      abel)
    have he := p.avg_mono (fun i _ => h₁ i)
    rw [Law.avg_add,Law.avg_const] at he
    exact he
  exact hx.step hy

theorem event_transfer {q : Law σ} {k l : σ → Law α} {A D : σ → Prop}
    (h : ∀ R : α → Prop, (q.bind k).probability R ≤ (q.bind l).probability R + e)
    (propagate : ∀ i j z, 0 < q.mass i → 0 < q.mass j → 0 < (k i).mass z →
        0 < (l j).mass z → A i → D j) : q.probability A ≤ q.probability D + e := by
  let R := fun z => ∃ i, 0 < q.mass i ∧ 0 < (k i).mass z ∧ A i
  have h1 : q.probability A ≤ (q.bind k).probability R := by
    unfold Law.probability
    rw [Law.avg_bind]
    apply Law.avg_mono
    intro i hi
    apply Law.le_avg
    intro z hz
    by_cases ha : A i
    · rw [if_pos ha,if_pos (show R z from ⟨i,hi,hz,ha⟩)]
    · rw [if_neg ha]
      split <;> norm_num
  have h2 : (q.bind l).probability R ≤ q.probability D := by
    unfold Law.probability
    rw [Law.avg_bind]
    apply Law.avg_mono
    intro j hj
    apply Law.avg_of_le
    intro z hz
    by_cases he : R z
    · obtain ⟨i,hi,hi',ha⟩ := he
      rw [if_pos (show R z from ⟨i,hi,hi',ha⟩),if_pos (propagate i j z hi hj hi' hz ha)]
    · rw [if_neg he]
      split <;> norm_num
  exact h1.trans ((h R).trans (add_le_add h2 le_rfl))

end Balls
end Cyclic

end

/-! ## 60. Many differences act as approximate periods -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α : Type}
  [Fintype ω] [Fintype σ] [Fintype α]

variable {B : Balls V} {p : Law ω} {X : ω → V} {q : Law σ} {U : σ → V}
  {f : σ → ω → σ} {k : σ → Law α} {t : ℕ}

theorem period_step (h : slot p X q U f) (hk : B.record q U t k)
    (e : ℝ) (a b : ω) (ha : 0 < p.mass a) (hb : 0 < p.mass b)
    (v : V) (hv : ∀ i j c, U (f j c)-(U (f i c)+v)=U (f j b)-U (f i a))
    (hc : ∀ R : α → Prop, (atSlot q f k a).probability R ≤ (atSlot q f k b).probability R + e) :
    B.moves q U v t e := by
  intro A D hAD
  have h₁ (c : ω) : q.probability (fun i => A (U (f i c))) ≤
      q.probability (fun i => D (U (f i c))) + e := by
    apply event_transfer (k := fun i => k (f i a)) (l := fun i => k (f i b)) hc
    intro i j z hi hj h₁ h₂ he
    apply hAD _ _ he
    rw [hv]
    exact hk _ _ z (h.positive hj hb) (h.positive hi ha) h₂ h₁
  have hh := p.avg_mono (fun i _ => h₁ i)
  rw [Law.avg_add,Law.avg_const] at hh
  unfold Law.probability at *
  rw [h.1 (fun x => if A (U x) then (1:ℝ) else 0),h.1 (fun x => if D (U x) then (1:ℝ) else 0)] at hh
  exact hh

theorem selected_periods (h : slot p X q U f) (hk : B.record q U t k)
    (e : ℝ) (he : 0 < e) (hc : 2*p.IC (atSlot q f k) ≤ e^2) :
    ∃ A : ω → Prop, 1/2 ≤ p.probability A ∧
      ∀ a b, A a → A b → B.moves q U (X a-X b) t (4*e) := by
  obtain ⟨A,hA,hp,hf⟩ := p.selected_inputs (atSlot q f k) _ he hc
  refine ⟨A,hA,?_⟩
  intro a b ha hb
  rcases h.2 with hpos|hneg
  · refine period_step h hk _ a b (hp a ha) (hp b hb) _ ?_ (hf a b ha hb)
    intro i j c
    rw [show U (f j c) - (U (f i c)+(X a-X b)) =
        (U (f j c)-U (f j b)) - (U (f i c)-U (f i a)) - (X a-X b)
        + (U (f j b)-U (f i a)) by abel,hpos j c b,hpos i c a]
    abel
  · refine period_step h hk _ b a (hp b hb) (hp a ha) _ ?_ (hf b a hb ha)
    intro i j c
    rw [show U (f j c) - (U (f i c)+(X a-X b)) =
        (U (f j c)-U (f j a)) - (U (f i c)-U (f i b)) - (X a-X b)
        + (U (f j a)-U (f i b)) by abel,hneg j c a,hneg i c b]
    abel

variable [Fintype H]

theorem near_periods (B : Balls V) (π : V →+ H)
    (hπ : B.reads π) (p : Law ω) (X : ω → V) (hi : Function.Injective (π ∘ X))
    (n t : ℕ) (e : ℝ) (he : 0 < e)
    (h : B.value p X (n+1) t < p.H + 2^n * e^2/2) :
    ∃ A : ω → Prop, 1/2 ≤ p.probability A ∧
      ∀ a b, A a → A b → B.moves (powerLaw p (n+1)) (walk X (n+1)) (X a-X b) t (4*e) := by
  obtain ⟨α,inst,k,hk,hc⟩ := B.record_low _ _ _ h
  obtain ⟨f,hf,hb⟩ := leaf_record B π hπ p X hi n t k hk
  refine selected_periods hf hk e he ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
  linarith only [hc,hb]

end Balls
end Cyclic

end

/-! ## 61. Support mass via relative entropy -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω α τ : Type}
  [Fintype ω] [Fintype α] [Fintype τ]

theorem prob_pos (p : Law ω) (A : ω → Prop) {i : ω} (hi : 0 < p.mass i) (ha : A i) :
    0 < p.probability A := by
  have h := p.mass_map_pos (eventVar A) hi
  rw [show eventVar A i = true by simp [eventVar,ha],event_mass] at h
  exact h

theorem KL_support (p q : Law ω) (h : p.dominated (fun x => x) q)
    (A : ω → Prop) (ha : ∀ i, 0 < p.mass i → A i) :
    -Real.log (q.probability A) ≤ p.KL q := by
  obtain ⟨i,hi,_⟩ := p.low_value (fun _ => 0) 1 (by simp)
  have hh := q.prob_pos A (h _ hi) (ha _ hi)
  have e : p.KL (q.given A) = p.KL q + Real.log (q.probability A) := by
    have h1 : p.avg (fun x => -Real.log ((q.given A).mass x)) =
        p.avg (fun x => -Real.log (q.mass x) + Real.log (q.probability A)) := by
      apply avg_congr
      intro a hai
      rw [given_mass _ _ hh,if_pos (ha a hai),Real.log_div (h a hai).ne' hh.ne']
      ring
    rw [avg_add,avg_const] at h1
    rw [KL,KL,h1]
    ring
  have he : p.dominated (fun x => x) (q.given A) := by
    intro a hai
    dsimp only
    rw [given_mass _ _ hh,if_pos (ha a hai)]
    exact div_pos (h a hai) hh
  linarith only [p.KL_nonneg _ he,e]

theorem mass_transfer [Nonempty ω] (p : Law ω) (A : ω → Prop) (ha : 1/2 ≤ p.probability A) :
    Real.exp (-(2*(Real.log (Fintype.card ω) - p.H+1))) ≤ (unif ω).probability A := by
  let q := unif ω
  have hpos : 0 < p.probability A := by linarith
  have hq : 0 < q.probability A := by
    obtain ⟨i,_,hi⟩ := (p.map_support (eventVar A) true).mp
      (by rwa [event_mass])
    exact q.prob_pos _ (unif_positive i) (by simpa [eventVar] using hi)
  let f := fun i => if A i then (q.probability A)⁻¹ else (1:ℝ)
  have h0 : p.dominated (fun x => x) q := fun _ _ => unif_positive _
  have h := p.gibbs q h0 f (by intro i; unfold f; split <;> positivity)
  have e : p.avg (fun i => Real.log (f i)) = -(Real.log (q.probability A))*p.probability A := by
    change _ = -(Real.log (q.probability A))*p.avg (fun i => if A i then 1 else 0)
    rw [← avg_smul]
    apply avg_congr
    intro i _
    by_cases hi : A i <;> simp [f,hi]
  have he : q.avg f ≤ 2 := by
    have h1 : q.avg f ≤ q.avg
        (fun i => 1 + (q.probability A)⁻¹ * (if A i then 1 else 0)) := by
      apply avg_mono
      intro i _
      by_cases hi : A i <;> simp [f,hi]
    rw [avg_add,avg_const,avg_smul] at h1
    change q.avg f ≤ 1+(q.probability A)⁻¹*q.probability A at h1
    rw [inv_mul_cancel₀ hq.ne'] at h1
    linarith
  have hn : 0 ≤ -Real.log (q.probability A) :=
    neg_nonneg.mpr (Real.log_nonpos hq.le (q.probability_le_one A))
  have ht : p.KL q = _ := p.KL_unif
  rw [e,ht] at h
  rw [← Real.le_log_iff_exp_le hq]
  linarith only [mul_le_mul_of_nonneg_left ha hn,h,he]

def gate (k : ω → Law α) (i : ω) (z : α) := 0 < (k i).mass z
def fibreCost (p : Law ω) (k : ω → Law α) (Y : ω → τ) (i : ω) :=
  Real.log ((p.map Y).mass (Y i)) - Real.log ((p.bind k).probability (gate k i))

def pin (p : Law ω) (k : ω → Law α) (Y : ω → τ) : Prop :=
  ∀ i j, 0 < p.mass i → 0 < p.mass j →
    ∀ z, gate k i z → gate k j z → Y i = Y j

theorem gate_positive (p : Law ω) (k : ω → Law α) {i : ω} (hi : 0 < p.mass i) :
    0 < (p.bind k).probability (gate k i) := by
  obtain ⟨z,hz,_⟩ := (k i).low_value (fun _ => 0) 1 (by simp)
  exact (p.bind k).prob_pos _ ((p.bind_support k z).mpr ⟨i,hi,hz⟩) hz

theorem fibre_bound (p : Law ω) (k : ω → Law α) (Y : ω → τ) :
    p.avg (p.fibreCost k Y) ≤ p.IC k - p.ent Y := by
  rw [IC_KL,ent_expand,← avg_sub]
  apply avg_mono
  intro i hi
  unfold fibreCost
  have he := (k i).KL_support (p.bind k) (p.dominated_response k i hi) (gate k i)
    (fun _ h => h)
  linarith only [he]

variable (p : Law ω) (k : ω → Law α) (Y : ω → τ)

theorem gate_bound {ι : Type} (S : Finset ι) (g : ι → ω) (y : τ) (hp : p.pin k Y)
    (h1 : ∀ i ∈ S, 0 < p.mass (g i))
    (h2 : ∀ i ∈ S, Y (g i) = y)
    (h3 : ∀ i ∈ S, ∀ j ∈ S, ∀ z, gate k (g i) z → gate k (g j) z → i = j) :
    ∑ i ∈ S, (p.bind k).probability (gate k (g i)) ≤ (p.map Y).mass y := by
  let f := fun z i => if gate k (g i) z then (1:ℝ) else 0
  have e : ∑ i ∈ S, (p.bind k).probability (gate k (g i)) =
      (p.bind k).avg (fun z => ∑ i ∈ S, f z i) := by
    unfold probability avg
    simp only [mul_sum]
    exact sum_comm
  rw [e,avg_bind,← avg_ite]
  apply avg_mono
  intro a ha
  apply avg_of_le
  intro z hz
  by_cases he : ∃ i ∈ S, gate k (g i) z
  · obtain ⟨i,hi,hz'⟩ := he
    have ey := (hp a (g i) ha (h1 i hi) z hz hz').trans (h2 i hi)
    rw [if_pos ey,sum_eq_single_of_mem i hi]
    · simp [f,hz']
    · intro j hj hne
      exact if_neg (fun h => hne (h3 j hj i hi z h hz'))
  · push Not at he
    have hzero : ∑ i ∈ S, f z i = 0 := sum_eq_zero fun i hi => if_neg (he i hi)
    rw [hzero]
    split <;> norm_num

theorem fibre_nonneg (hp : p.pin k Y) (i : ω) (hi : 0 < p.mass i) :
    0 ≤ p.fibreCost k Y i := by
  have h := p.gate_bound k Y ({i} : Finset ω) (fun x => x) (Y i) hp
    (by simp [hi]) (by simp) (by simp)
  rw [sum_singleton] at h
  exact sub_nonneg.mpr (Real.log_le_log (p.gate_positive k hi) h)

theorem gates_packing {ι : Type} (S : Finset ι) (g : ι → ω) (y : τ)
    (b : ℝ) (hp : p.pin k Y) (h1 : ∀ i ∈ S, 0 < p.mass (g i))
    (h2 : ∀ i ∈ S, Y (g i) = y)
    (h3 : ∀ i ∈ S, ∀ j ∈ S, ∀ z, gate k (g i) z → gate k (g j) z → i = j)
    (h4 : ∀ i ∈ S, p.fibreCost k Y (g i) ≤ b) :
    (S.card:ℝ) ≤ Real.exp b := by
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have e := p.mass_map_pos Y (h1 i hi)
    rw [h2 i hi] at e
    have hh : (S.card:ℝ)*(p.map Y).mass y ≤
        Real.exp b * ∑ i ∈ S, (p.bind k).probability (gate k (g i)) := by
      rw [← nsmul_eq_mul,← sum_const,mul_sum]
      apply sum_le_sum
      intro j hj
      have h := h4 j hj
      have hg := p.gate_positive k (h1 j hj)
      rw [fibreCost,h2 j hj,← Real.log_div e.ne' hg.ne'] at h
      exact (div_le_iff₀ hg).mp ((Real.log_le_iff_le_exp (div_pos e hg)).mp h)
    apply le_of_mul_le_mul_right _ e
    exact hh.trans (mul_le_mul_of_nonneg_left (p.gate_bound k Y S g y hp h1 h2 h3)
      (Real.exp_pos _).le)
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

end Law
end Cyclic

end

/-! ## 62. A packing estimate within each horizontal fibre -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

variable {ι : Type}

def apart (B : Balls V) (I : Finset ι) (v : ι → V) (t : ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, B.near t (v i - v j) → i = j

variable (B : Balls V) (p : Law ω) (X : ω → V) (π : V →+ H)
    (k : ω → Law α) (s t : ℕ) (v : ι → V) (I : Finset ι)

theorem pin_record [Fintype H] (hπ : B.reads π) (hr : B.record p X t k) :
    p.pin k (π ∘ X) := by
  intro i j hi hj z h1 h2
  have h := hπ (hr _ _ _ hi hj h1 h2)
  rw [map_sub,sub_eq_zero] at h
  exact h

def hit (A : ω → Prop) (i : ι) (w : V) : Prop :=
  ∃ a, A a ∧ B.near s (w-(X a + v i))

theorem local_packing [Fintype H] (hπ : B.reads π) (hr : B.record p X t k)
    (hs : B.apart I v (s+s+t)) (hv : ∀ i ∈ I, π (v i) = 0) (w : V) (b : ℝ)
    (A : ω → Prop) (ha : ∀ i, A i → 0 < p.mass i ∧ p.fibreCost k (π ∘ X) i ≤ b) :
    ((I.filter (fun i => B.hit X s v A i w)).card : ℝ) ≤ Real.exp b := by
  let S := I.filter (fun i => B.hit X s v A i w)
  have : Nonempty ω := p.type_nonempty
  have hex (i : ι) : ∃ a, i ∈ S → A a ∧ B.near s (w-(X a + v i)) := by
    by_cases hi : i ∈ S
    · obtain ⟨a,h⟩ := (mem_filter.mp hi).2
      exact ⟨a,fun _ => h⟩
    · exact ⟨Classical.arbitrary ω,fun h => (hi h).elim⟩
  choose g hg using hex
  have hp i hi := (ha _ (hg i hi).1).1
  apply p.gates_packing k (π ∘ X) S g (π w) b (B.pin_record p X π k t hπ hr) hp
  · intro i hi
    have e := hπ (hg i hi).2
    rw [map_sub,map_add,hv i (mem_filter.mp hi).1,add_zero,sub_eq_zero] at e
    exact e.symm
  · intro i hi j hj z gi gj
    apply hs _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
    have h1 := B.minus (hg j hj).2 (hg i hi).2
    have h2 := hr _ _ z (hp j hj) (hp i hi) gj gi
    apply Eq.mp _ (B.triangle h1 h2)
    congr 1
    abel
  · exact fun i hi => (ha _ (hg i hi).1).2

theorem packing [Fintype H] (hπ : B.reads π) (hr : B.record p X t k)
    (hs : B.apart I v (s+s+t)) (hv : ∀ i ∈ I, π (v i) = 0)
    (hm : ∀ i ∈ I, B.moves p X (v i) s (1/4))
    (b : ℝ) (hb : 0 < b) (hc : p.IC k - p.ent (π ∘ X) ≤ b) :
    (I.card:ℝ) ≤ 4*Real.exp (2*b) := by
  let C := p.fibreCost k (π ∘ X)
  let A := fun i => 0 < p.mass i ∧ C i ≤ 2*b
  have ha : 1/2 ≤ p.probability A := by
    apply Law.many_small _ C _ (by positivity)
    · exact p.fibre_nonneg k _ (B.pin_record p X π k t hπ hr)
    · exact mul_le_mul_of_nonneg_left ((p.fibre_bound k _).trans hc) (by norm_num)
  let E := fun x => ∃ i, A i ∧ X i = x
  have he : 1/2 ≤ p.probability (E ∘ X) :=
    ha.trans (p.probability_mono (fun i hi => ⟨i,hi,rfl⟩))
  have h1 (i : ι) (hi : i ∈ I) :
      1/4 ≤ p.probability ((B.hit X s v A i) ∘ X) := by
    have hh := hm i hi E (B.hit X s v A i)
      (by rintro _ y ⟨a,hA,rfl⟩ ht; exact ⟨a,hA,ht⟩)
    linarith only [hh,he]
  have h2 : ∑ i ∈ I, p.probability ((B.hit X s v A i) ∘ X) ≤ Real.exp (2*b) := by
    unfold Law.probability Law.avg
    rw [sum_comm]
    simp only [← mul_sum,Function.comp_apply,sum_boole]
    exact p.avg_of_le fun i _ => B.local_packing p X π k s t v I hπ hr hs hv (X i)
      (2*b) A (fun _ hi => hi)
  have h3 := (sum_le_sum h1).trans h2
  rw [sum_const,nsmul_eq_mul] at h3
  linarith only [h3]

end Balls
end Cyclic

end

/-! ## 63. From separated subset sums to a signed span -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

def total (u : Finset V) : V := ∑ x ∈ u, x

def dissociated (B : Balls V) (T : Finset V) (t : ℕ) :=
  B.apart T.powerset total t

def spans (B : Balls V) (T : Finset V) (t : ℕ) (x : V) : Prop :=
  ∃ a ⊆ T, ∃ b ⊆ T, B.near t (x - (total a - total b))

variable (B : Balls V) (T : Finset V) (t : ℕ)

theorem spans_member {x : V} (hx : x ∈ T) : B.spans T t x := by
  refine ⟨{x},singleton_subset_iff.mpr hx,∅,empty_subset _,?_⟩
  simpa [total] using B.zero t

theorem eliminate {x : V} (a b : Finset V) (ha : a ⊆ insert x T) (hb : b ⊆ T)
    (hax : x ∈ a) (h : B.near t (total a - total b)) : B.spans T t x := by
  have e : total a = total (a.erase x) + x := (sum_erase_add _ (fun i => i) hax).symm
  refine ⟨b,hb,a.erase x,?_,?_⟩
  · intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    exact (mem_insert.mp (ha hy')).resolve_left hne
  · rw [e] at h
    apply Eq.mp _ h
    congr 1
    abel

theorem enlarge {x : V} (h : B.dissociated T t) (hx : ¬ B.spans T t x) :
    B.dissociated (insert x T) t := by
  intro a ha b hb he
  rw [mem_powerset] at ha hb
  have old (s : Finset V) (hs : s ⊆ insert x T) (he : x ∉ s) : s ⊆ T := by
    intro i hi
    exact (mem_insert.mp (hs hi)).resolve_left (by rintro rfl; exact he hi)
  by_cases e₁ : x ∈ a
  · by_cases e₂ : x ∈ b
    · have ia : total a = total (a.erase x) + x := (sum_erase_add _ (fun i => i) e₁).symm
      have ib : total b = total (b.erase x) + x := (sum_erase_add _ (fun i => i) e₂).symm
      rw [ia,ib,add_sub_add_right_eq_sub] at he
      have e₃ := h (a.erase x) (mem_powerset.mpr (old _ ((erase_subset _ _).trans ha)
        (notMem_erase _ _))) (b.erase x) (mem_powerset.mpr (old _ ((erase_subset _ _).trans hb)
        (notMem_erase _ _))) he
      exact (insert_erase e₁).symm.trans ((congrArg (insert x) e₃).trans (insert_erase e₂))
    · exact (hx (B.eliminate T t a b ha (old _ hb e₂) e₁ he)).elim
  · by_cases e₂ : x ∈ b
    · exact (hx (B.eliminate T t b a hb (old _ ha e₁) e₂ (B.symm he))).elim
    · exact h a (mem_powerset.mpr (old _ ha e₁)) b (mem_powerset.mpr (old _ hb e₂)) he

theorem greedy (D : Set V) (m : ℕ)
    (h : ∀ T : Finset V, (↑T : Set V) ⊆ D → T.card = m → B.dissociated T t → False) :
    ∃ T : Finset V, (↑T : Set V) ⊆ D ∧ T.card < m ∧ ∀ x ∈ D, B.spans T t x := by
  by_contra! he
  have hi (n : ℕ) (hn : n ≤ m) :
      ∃ T : Finset V, (↑T : Set V) ⊆ D ∧ T.card = n ∧ B.dissociated T t := by
    induction n with
    | zero =>
      refine ⟨∅,by simp,rfl,?_⟩
      intro a ha b hb _
      simp at ha hb
      rw [ha,hb]
    | succ n ih =>
      obtain ⟨S,hs,hc,hd⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨x,hx,hu⟩ := he S hs (by omega)
      have hn' : x ∉ S := fun e => hu (B.spans_member S t e)
      refine ⟨insert x S,?_,by rw [card_insert_of_notMem hn',hc],B.enlarge S t hd hu⟩
      intro y hy
      rcases mem_insert.mp hy with h'|h'
      · exact h' ▸ hx
      · exact hs h'
  obtain ⟨S,hs,hc,hd⟩ := hi m le_rfl
  exact h S hs hc hd

variable {B t} {p : Law ω} {X : ω → V}

theorem sum_moves {e : ℝ} (h : ∀ x ∈ T, B.moves p X x t e) :
    B.moves p X (total T) (T.card*t) (T.card*e) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [total,sum_empty,card_empty,Nat.cast_zero,zero_mul]
    exact moves.zero le_rfl
  | @insert x S hn ih =>
    have h' := (h x (mem_insert_self _ _)).step (ih (fun y hy => h y (mem_insert_of_mem hy)))
    rw [total,sum_insert hn,card_insert_of_notMem hn,Nat.cast_succ,Nat.add_mul,Nat.one_mul,
      add_mul,one_mul,Nat.add_comm _ t,add_comm (_*e) e]
    exact h'

theorem no_large [Fintype H] (π : V →+ H) (hπ : B.reads π) {k : ω → Law α}
    {h : ℕ} (hr : B.record p X h k) {e b : ℝ} (hb : 0 < b)
    (hc : p.IC k - p.ent (π ∘ X) ≤ b) (he : 0 ≤ e)
    (hm : ∀ x ∈ T, B.moves p X x t e) (hv : ∀ x ∈ T, π x = 0)
    (ht : (T.card:ℝ) * e ≤ 1/4) (hx : 4*Real.exp (2*b) < 2^T.card) :
    ¬B.dissociated T (T.card*t+T.card*t+h) := by
  intro hd
  have h1 (i) (hi : i ∈ T.powerset) : π (total i) = 0 := by
    rw [total,map_sum]
    exact sum_eq_zero fun x h => hv x (mem_powerset.mp hi h)
  have h2 (i) (hi : i ∈ T.powerset) : B.moves p X (total i) (T.card*t) (1/4) := by
    have hi' := mem_powerset.mp hi
    have hh := card_le_card hi'
    exact (sum_moves i (fun x h => hm x (hi' h))).mono
      (Nat.mul_le_mul_right _ hh) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) he).trans ht)
  have h3 := B.packing p X π k _ _ total T.powerset hπ hr hd h1 h2 b hb hc
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat] at h3
  exact hx.not_ge h3

theorem compression [Fintype H] (π : V →+ H) (hπ : B.reads π) {k : ω → Law α}
    {h : ℕ} (hr : B.record p X h k) {e b : ℝ} (hb : 0 < b)
    (hc : p.IC k - p.ent (π ∘ X) ≤ b) (he : 0 ≤ e)
    (D : Set V) (hm : ∀ x ∈ D, B.moves p X x t e) (hv : ∀ x ∈ D, π x = 0)
    (m : ℕ) (ht : (m:ℝ) * e ≤ 1/4) (hx : 4*Real.exp (2*b) < 2^m) :
    ∃ T : Finset V, (↑T : Set V) ⊆ D ∧ T.card < m ∧
      ∀ x ∈ D, B.spans T (m*t+m*t+h) x := by
  apply greedy
  intro T hT heq hd
  subst m
  exact no_large T π hπ hr hb hc he (fun x h => hm x (hT h)) (fun x h => hv x (hT h)) ht hx hd

end Balls
end Cyclic

end

/-! ## 64. Removing the horizontal entropy conditionally on vertical labels -/

noncomputable section
open Finset
open scoped Classical

namespace Cyclic
namespace Law
set_option autoImplicit false

variable {ω σ α β τ : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β] [Fintype τ]

variable (p : Law ω) (Z : ω → σ) (k : ω → Law α)

def reduceCode (i : ω) := (p.post Z (Z i)).bind k

theorem reduced_IC : p.IC (p.reduceCode Z k) = p.IC k - p.kI Z k := by
  have he : p.bind (p.reduceCode Z k) = p.bind k := by
    apply avg_ext
    intro f
    simp only [reduceCode,avg_bind]
    have h := p.avg_post Z (fun _ x => (k x).avg f)
    rw [avg_map] at h
    exact h
  rw [IC,he,IC,kI,kH_chain,avg_map]
  unfold reduceCode
  ring

theorem reduced_info (Y : ω → β) (h : p.pin k Y) :
    p.IC (p.reduceCode Z k) ≤ p.IC k - p.cond Y Z := by
  have hi (a : σ) (ha : 0 < (p.map Z).mass a) :
      (p.post Z a).ent Y ≤ (p.post Z a).IC k := by
    apply IC_determ
    exact fun i j b hi hj hk hk' =>
      h i j (p.post_support _ ha hi).2 (p.post_support _ ha hj).2 b hk hk'
  have hh := (p.map Z).avg_mono hi
  simp only [IC,avg_sub] at hh
  rw [avg_post p Z (fun _ x => (k x).H)] at hh
  rw [reduced_IC,chain,kI,kH_chain]
  exact sub_le_sub_left hh _

theorem reduce_witness {i : ω} {z : α} (hi : 0 < p.mass i)
    (hz : 0 < (p.reduceCode Z k i).mass z) :
    ∃ j, 0 < p.mass j ∧ Z j = Z i ∧ 0 < (k j).mass z := by
  obtain ⟨j,hj,he⟩ := ((p.post Z (Z i)).bind_support k z).mp hz
  have hh := p.post_support Z (p.mass_map_pos Z hi) hj
  exact ⟨j,hh.2,hh.1,he⟩

theorem cond_delta {H : Type} [AddCommGroup H] [Fintype H]
    (X : ω → H) (q : Law α) (Y : α → H) (T : α → β) :
    p.cond X Z ≤ (p.prod q).cond (Balls.diff X Y) (fun a => (Z a.1,T a.2)) := by
  have he := p.cond_prod_right q X Z
  have hh : (p.prod q).cond (Balls.diff X Y) ((Z ∘ Prod.fst) ⊗ᵥ Prod.snd) =
      (p.prod q).cond (X ∘ Prod.fst) ((Z ∘ Prod.fst) ⊗ᵥ Prod.snd) := by
    apply ent_cond_inj
    intro i j e
    have h := ((pair_eq_iff _ _ _ _).mp e).2
    dsimp only [Function.comp_apply,Balls.diff]
    rw [h,sub_left_inj]
  rw [← he,← hh]
  apply cond_le_cond
  exact fun i j e => congrArg (fun a => (a.1,T a.2)) e

end Law

namespace Balls
variable {V W H : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup H]
variable {ω σ α : Type} [Fintype ω] [Fintype σ] [Fintype α]

def leaves (Z : ω → σ) (n : ℕ) : Tree ω n → Tree σ n :=
  Nat.rec (motive := fun k => Tree ω k → Tree σ k) Z
    (fun _ f i => (f i.1,f i.2)) n

omit [Fintype ω] [Fintype σ] in
theorem leaves_det (Z : ω → σ) (X : ω → V) (h : determines Z X) (n : ℕ) :
    determines (leaves Z n) (walk X n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x y e
    have h1 := ih x.1 y.1 (congrArg Prod.fst e)
    have h2 := ih x.2 y.2 (congrArg Prod.snd e)
    exact congrArg₂ (· - ·) h1 h2

theorem hidden [Fintype H] (p : Law ω) (Z : ω → σ) (X : ω → H) (hi : Function.Injective X)
    (n : ℕ) : p.H - Real.log (Fintype.card σ) ≤
      (powerLaw p n).cond (walk X n) (leaves Z n) := by
  induction n with
  | zero =>
    change p.H - _ ≤ p.cond X Z
    have e : p.H ≤ p.ent (X ⊗ᵥ Z) :=
      (p.H_map_inj X hi).symm.le.trans
        (p.ent_le fun _ _ eq => congrArg Prod.fst eq)
    exact sub_le_sub e (p.ent_card _)
  | succ n ih =>
    exact ih.trans ((powerLaw p n).cond_delta (leaves Z n) (walk X n) (powerLaw p n)
      (walk X n) (leaves Z n))

variable (B : Balls V) (C : Balls W) (p : Law ω) (X : ω → V)
  (Z : ω → σ) (π : V →+ H) (f : V →+ W)

theorem project_record (k : ω → Law α) (t : ℕ)
    (hk : B.record p X t k) (hf : ∀ v, B.near t v → C.near t (f v))
    (he : determines Z (f ∘ X)) : C.record p (f ∘ X) t (p.reduceCode Z k) := by
  intro i j z hi hj h1 h2
  obtain ⟨i',hi',he₁,h₁⟩ := p.reduce_witness Z k hi h1
  obtain ⟨j',hj',he₂,h₂⟩ := p.reduce_witness Z k hj h2
  rw [← he _ _ he₁,← he _ _ he₂]
  have hh := hf _ (hk _ _ z hi' hj' h₁ h₂)
  rw [map_sub] at hh
  exact hh

theorem project_power [Fintype H] (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
    (hf : ∀ t v, B.near t v → C.near t (f v))
    (he : determines Z (f ∘ X)) (n t : ℕ) (k : Tree ω n → Law α)
    (hk : B.record (powerLaw p n) (walk X n) t k) :
    let P := powerLaw p n
    let l := P.reduceCode (leaves Z n) k
    C.record P (f ∘ walk X n) t l ∧ P.IC l ≤ P.IC k - p.H + Real.log (Fintype.card σ) := by
  constructor
  · apply B.project_record C _ _ _ _ _ _ hk (hf t)
    rw [walk_map]
    exact leaves_det _ _ he n
  · have h := (powerLaw p n).reduced_info (leaves Z n) k _ (B.pin_record _ _ π _ _ hπ hk)
    rw [walk_map] at h
    have hh := hidden p Z _ hi n
    linarith only [h,hh]

end Balls
end Cyclic

end

/-! ## 65. Explicit polynomial parameter bounds -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false
set_option exponentiation.threshold 8100

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

def volume (k : ℕ) : ℝ := 2^k
def steps (k : ℕ) : ℕ := 20*k+1
def count (k : ℕ) : ℕ := 2^(4*k)
def error (k : ℕ) : ℝ := 1/(16*(volume k)^6)
def allow (k : ℕ) : ℝ := 500*(volume k)^2
def bnd (k : ℕ) : ℝ := 5000*(volume k)^3
def radius (k : ℕ) := (2:ℕ)^(8000*k)

theorem choice (L : ℝ) (h : 1 ≤ L) :
    ∃ k, 100000*L ≤ volume k ∧ volume k ≤ 200000*L := by
  have hex : ∃ k : ℕ, 100000*L ≤ 2^k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (100000*L)
    exact ⟨k,by linarith [Law.two_power_bound k]⟩
  let k := Nat.find hex
  have hk : 100000*L ≤ 2^k := Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  have ht : k ≠ 0 := by
    intro hz; rw [hz,pow_zero] at hk; linarith
  have hu : k-1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos
  have hm := lt_of_not_ge (Nat.find_min hex hu)
  have he : volume k = 2^(k-1)*2 := by
    rw [volume,← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]
  linarith only [he,hm]

variable (k : ℕ)

theorem volume_pos : 0 < volume k := by unfold volume; positivity
theorem err_pos : 0 < error k := by unfold error volume; positivity
theorem allow_pos : 0 < allow k := by unfold allow volume; positivity
theorem bnd_pos : 0 < bnd k := by unfold bnd volume; positivity

theorem count_eq : (count k : ℝ) = (volume k)^4 := by
  unfold count volume
  push_cast
  rw [Nat.mul_comm,pow_mul]

theorem err_count :
    (count k:ℝ) * (4*error k * (volume k)^2) ≤ 1/4 := by
  have h := volume_pos k
  rw [count_eq,error]
  apply le_of_eq
  field_simp
  ring

variable (h : 100000 ≤ volume k)
include h

theorem err_count_small : (count k:ℝ) * (4*error k) ≤ 1/4 := by
  apply le_trans _ (err_count k)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_mul_of_one_le_right (by linarith [err_pos k]) (one_le_pow₀ (by linarith))

theorem err_allow : allow k < 2^(20*k) * (error k)^2 / 2 := by
  have h2 : 1000000 ≤ volume k ^ 6 := by
    have hh : 100000^2 ≤ volume k^2 := pow_le_pow_left₀ (by norm_num) h _
    have hn := pow_le_pow_right₀ (by linarith : 1 ≤ volume k) (by decide : 2 ≤ 6)
    linarith
  have he : (2:ℝ)^(20*k) = volume k ^ 20 := by rw [volume,Nat.mul_comm,pow_mul]
  rw [allow,error,he]
  have hp := volume_pos k
  field_simp
  linarith only [h2]

theorem count_big : 4*Real.exp (2*bnd k) < 2^count k := by
  have he : (1:ℝ) ≤ 2*Real.log 2 := Fourier.log_two le_rfl
  have hc : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp,Real.log_pow,
    count_eq,bnd,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  have ht := mul_le_mul_of_nonneg_right he (pow_nonneg (volume_pos k).le 4)
  have hu := mul_le_mul_of_nonneg_right h (pow_nonneg (volume_pos k).le 3)
  have hv := one_le_pow₀ (by linarith : 1 ≤ volume k) (n := 3)
  linarith only [ht,hu,hv,hc]

theorem allow_small : allow k + volume k ≤ bnd k := by
  have h1 : 1 ≤ volume k := by linarith
  have h2 : volume k ≤ volume k^3 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  have h3 := pow_le_pow_right₀ h1 (by decide : 2 ≤ 3)
  rw [allow,bnd]
  linarith

theorem loss_to_allow {L c : ℝ} (hl : L ≤ volume k) (hc : c ≤ L) :
    (51/50)^(steps k+2) * (200*c) < allow k := by
  have h1 : (51/50:ℝ)^(steps k+2) ≤ 2*volume k := by
    rw [steps,show 20*k+1+2=20*k+3 by omega,pow_add,pow_mul]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (51/50)^20)
      (by norm_num : (51/50:ℝ)^20 ≤ 2) k
    apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
    rw [volume,mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold allow
  calc
    _ ≤ (51/50)^(steps k+2) * (200*volume k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2*volume k * (200*volume k) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    _ < _ := by linarith only [sq_pos_of_pos (volume_pos k)]

theorem radius_le : expansion^(steps k + 2) ≤ (2^k)^7000 := by
  have hk : k ≠ 0 := by intro e; rw [e,volume,pow_zero] at h; norm_num at h
  have e : expansion ≤ 2^304 := by unfold expansion; decide
  apply le_trans (Nat.pow_le_pow_left e (steps k+2))
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold steps; omega)

theorem nat_volume : 100000 ≤ 2^k := by
  unfold volume at h
  exact_mod_cast h

theorem prod_height {m j : ℕ} (hm : m ≤ (2^k)^2) (hj : j ≤ 2^k) :
    count k*(m*expansion^(steps k)) + count k*(m*expansion^(steps k)) +
      (2*j+1)*expansion^(steps k+2) ≤ radius k := by
  let z := (2:ℕ)^k
  have h0 : 100000 ≤ z := nat_volume k h
  have h1 : 1 ≤ z := by omega
  have h2 : expansion^(steps k) ≤ z^7000 :=
    (Nat.pow_le_pow_right (by unfold expansion; decide) (show steps k ≤ steps k+2 by omega)).trans
      (radius_le k h)
  have h3 : count k = z^4 := by rw [count,Nat.mul_comm, pow_mul]
  have e : count k*(m*expansion^(steps k)) ≤ z^7006 := by
    rw [h3]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm h2)).trans_eq (by ring)
  have g : 2*j + 1 ≤ z^6 := by
    have a : 2*j + 1 ≤ 3*z := by change j ≤ z at hj; omega
    have b : 3*z ≤ z*z := Nat.mul_le_mul_right _ (by omega)
    exact (a.trans b).trans (by rw [← sq]; exact Nat.pow_le_pow_right h1 (by decide))
  have u : (2*j+1)*expansion^(steps k+2) ≤ z^7006 :=
    (Nat.mul_le_mul g (radius_le k h)).trans_eq (by change z^6*z^7000 = z^7006; ring)
  have e' : 3*z^7006 ≤ z^8000 := by
    apply le_trans (Nat.mul_le_mul_right (z^7006) (show 3 ≤ z by omega))
    rw [← pow_succ']
    exact Nat.pow_le_pow_right h1 (by decide)
  have hh : radius k = z^8000 := by rw [radius,Nat.mul_comm,pow_mul]
  rw [hh]
  apply le_trans _ e'
  omega

end Balls
end Cyclic

end

/-! ## 66. Choosing a common large subset of inputs -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

variable [Fintype H] [Nonempty ω]
variable (B : Balls V) (π : V →+ H) (X : ω → V) (φ : ω × ω → α)
    (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
    (hφ : B.precise X φ 1)

omit [Nonempty ω] in
theorem large_set (p : Law ω) (L : ℝ) (hL : 1 ≤ L)
    (h : Real.log (Fintype.card ω) - p.H ≤ 1000*L)
    (A : ω → Prop) (ha : 1/2 ≤ p.probability A) :
    Real.exp (-(2002*L)) * Fintype.card ω ≤ ((univ.filter A).card:ℝ) := by
  have : Nonempty ω := p.type_nonempty
  have hm := p.mass_transfer A ha
  rw [Law.unif_prob] at hm
  rw [← le_div_iff₀ (by positivity)]
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) hm

include hπ hi hφ in
theorem walk_choice (L : ℝ) (hL : 1 ≤ L) (k : ℕ) (hk : 100000*L ≤ volume k)
    (hu : Real.log (Fintype.card α) ≤ Real.log (Fintype.card ω)+L) :
    ∃ (p : Law ω) (A : ω → Prop), Real.exp (-(2002*L)) * Fintype.card ω ≤
      ((univ.filter A).card:ℝ) ∧
      (∀ a b, A a → A b → B.moves (powerLaw p (steps k)) (walk X (steps k))
        (X a-X b) (expansion^(steps k)) (4*error k)) ∧
      (∀ l ≤ 2, B.value p X (steps k+l) (expansion^(steps k+l)) < p.H+allow k) := by
  obtain ⟨p,q,h⟩ := ideal_exists φ
  have hn := B.loss_nonneg p q X φ π hπ hi hφ
  obtain ⟨hd,hs⟩ := base_bounds p q φ h hn L hu
  have h0 : 100000 ≤ volume k := by linarith
  have h1 : L ≤ volume k := by linarith
  have h₂ (l : ℕ) (hl : l ≤ 2) :
      B.value p X (steps k+l) (expansion^(steps k+l)) < p.H+allow k := by
    apply lt_of_le_of_lt (B.slow_record p q X φ π hπ hi hφ h _)
    apply add_lt_add_right
    have h3 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 51/50)
      (Nat.add_le_add_left hl (steps k))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (by positivity))
      (loss_to_allow k h0 h1 hd)
  have h4 : B.value p X (20*k+1) (expansion^(steps k)) < p.H+2^(20*k)*error k^2/2 :=
    lt_trans (h₂ 0 (by decide)) (add_lt_add_right (err_allow k h0) _)
  obtain ⟨A,hA,hm⟩ := B.near_periods π hπ p X hi _ _ _ (err_pos k) h4
  exact ⟨p,A,large_set p L hL hs A hA,hm,h₂⟩

set_option exponentiation.threshold 8100

theorem count_radius (k : ℕ) : count k ≤ radius k := by
  unfold count radius
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by norm_num))

theorem radius_poly (k : ℕ) (L : ℝ) (hk : volume k ≤ 200000*L) :
    (radius k:ℝ) ≤ (200000*L)^8000 := by
  unfold radius
  push_cast
  rw [Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (volume_pos k).le hk _

theorem span_more {T : Finset V} {x : V} {t s : ℕ} (h : B.spans T t x)
    (hle : t ≤ s) : B.spans T s x := by
  obtain ⟨a,ha,b,hb,hx⟩ := h
  exact ⟨a,ha,b,hb,B.mono hle hx⟩

theorem plain_height (k : ℕ) (h : 100000 ≤ volume k) :
    count k*expansion^(steps k)+count k*expansion^(steps k)+expansion^(steps k) ≤ radius k := by
  have ht := prod_height k h (m:=1) (j:=0) (one_le_pow₀ (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))) (Nat.zero_le _)
  simp at ht
  have e := Nat.pow_le_pow_right (n:=expansion) (by unfold expansion; decide)
    (show steps k ≤ steps k+2 by omega)
  omega

end Balls
end Cyclic

end

/-! ## 67. Compression with a finite image bound -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α σ : Type}
  [Fintype ω] [Fintype α] [Fintype σ]

set_option exponentiation.threshold 8100

variable {W : Type} [AddCommGroup W] [Fintype H] [Nonempty ω]

theorem measured_choice (S : ω → Prop) (L : ℝ)
    (h : Real.exp (-(2002*L)) * Fintype.card ω ≤ ((univ.filter S).card:ℝ)) : ∃ i, S i := by
  have he : 0 < ((univ.filter S).card:ℝ) :=
    lt_of_lt_of_le (by positivity) h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter S).card by exact_mod_cast he)
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem plain (B : Balls V) (C : Balls W) (π : V →+ H) (hπ : B.reads π)
    (f : V →+ W) (hf : ∀ t v, B.near t v → C.near t (f v))
    (X : ω → V) (hi : Function.Injective (π ∘ X))
    (Z : ω → σ) (hz : determines Z (f ∘ X))
    (φ : ω × ω → α) (hφ : B.precise X φ 1) (L : ℝ) (hL : 1 ≤ L)
    (hu : Real.log (Fintype.card α) ≤ Real.log (Fintype.card ω)+L) :
    ∃ (S : ω → Prop) (x₀ : ω) (T : Finset W) (Q : ℕ),
      Real.exp (-(2002*L)) * Fintype.card ω ≤ ((univ.filter S).card:ℝ) ∧ S x₀ ∧
      (Q:ℝ) ≤ (200000*(L+Real.log (Fintype.card σ)))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, ∃ i, S i ∧ f (X i) - f (X x₀) = z) ∧
      ∀ i, S i → C.spans T Q (f (X i) - f (X x₀)) := by
  have : Nonempty σ := Nonempty.map Z inferInstance
  have hm : 0 ≤ Real.log (Fintype.card σ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=σ))
  obtain ⟨k,hk,hk'⟩ := choice (L + Real.log (Fintype.card σ)) (by linarith)
  have h : 100000 ≤ volume k := by linarith
  obtain ⟨p,S,hS,h1,h2⟩ := B.walk_choice π X φ hπ hi hφ L hL k (by linarith) hu
  obtain ⟨x₀,h₀⟩ := measured_choice S L hS
  let n := steps k
  let P := powerLaw p n
  let A := walk X n
  let t := expansion^n
  let D := {z | ∃ i, S i ∧ f (X i) - f (X x₀) = z}
  obtain ⟨β,fin,m,hr,hc⟩ := B.record_low P A t (h2 0 (by decide))
  obtain ⟨hC,hI⟩ := B.project_power C p X Z π f hπ hi hf hz n t m hr
  let u := P.reduceCode (leaves Z n) m
  let ρ : W →+ H := 0
  have hρ : C.reads ρ := fun _ => rfl
  have h3 : P.IC u - P.ent (ρ ∘ f ∘ A) ≤ bnd k := by
    have he := allow_small k h
    change P.IC u ≤ P.IC m - p.H + Real.log (Fintype.card σ) at hI
    linarith only [hc,hI,he,hk,hL,hm,P.ent_nonneg (ρ ∘ f ∘ A)]
  have h4 (z) (hz : z ∈ D) :
      C.moves P (f ∘ A) z t (4*error k) := by
    obtain ⟨i,hi',rfl⟩ := hz
    rw [← map_sub]
    exact (h1 i x₀ hi' h₀).map f (hf _)
  obtain ⟨T,hT,hcT,hspan⟩ := compression ρ hρ hC (bnd_pos k) h3
    (by have := err_pos k; positivity) D h4 (fun _ _ => rfl)
    (count k) (err_count_small k h) (count_big k h)
  exact ⟨S,x₀,T,radius k,hS,h₀,radius_poly k _ hk',hcT.le.trans (count_radius k),
    fun _ hz => hT hz,fun i hi' => C.span_more (hspan _ ⟨i,hi',rfl⟩) (plain_height k h)⟩

end Balls
end Cyclic

end

/-! ## 68. Removing independent auxiliary variables -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α τ : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype τ]

variable (B : Balls V) (p : Law ω) (q : Law σ) (X : ω → V) (Y : σ → V)
    (k : ω × σ → Law α) (t : ℕ)

theorem erase_aux (h : B.record (p.prod q) (X ∘ Prod.fst) t k) :
    B.record p X t (Law.margL q k) := by
  intro i j z hi hj h1 h2
  obtain ⟨a,ha,he⟩ := (q.bind_support (fun a => k (i,a)) z).mp h1
  obtain ⟨b,hb,hf⟩ := (q.bind_support (fun b => k (j,b)) z).mp h2
  exact h _ _ z ((p.prod_pos q _ _).mpr ⟨hi,ha⟩) ((p.prod_pos q _ _).mpr ⟨hj,hb⟩) he hf

theorem subtract_aux (D : σ → τ)
    (h : ∀ i, 0 < p.mass i → q.pin (fun j => k (i,j)) D) :
    p.IC (Law.margL q k) + q.ent D ≤ (p.prod q).IC k := by
  rw [Law.IC_chains]
  apply add_le_add le_rfl
  exact p.le_avg fun i hi => q.IC_determ _ _
    fun x y z hx hy he hf => h i hi x y hx hy z he hf

theorem rate_drop_fresh (h : B.record (p.prod q) (fun i => X i.1 + Y i.2) t k) :
    B.rate p X t ≤ (p.prod q).IC k := by
  have he : (q.prod p).map Prod.swap = p.prod q := by
    apply Law.avg_ext
    intro f
    simp only [Law.avg_map,Law.avg_prod,Prod.swap_prod_mk]
    rw [Law.avg_swap]
  have hh := (q.prod p).IC_precomp Prod.swap k
  rw [he,Law.IC_chains] at hh
  rw [← hh]
  apply le_add_of_nonneg_of_le (Law.IC_nonneg _ _)
  apply Law.le_avg
  intro i hi
  apply B.rate_le
  apply B.record_of_translate _ _ _ (Y i)
  intro a b z ha hb h1 h2
  exact h (a,i) (b,i) z ((p.prod_pos q _ _).mpr ⟨ha,hi⟩)
    ((p.prod_pos q _ _).mpr ⟨hb,hi⟩) h1 h2

theorem record_pullback (g : σ → ω) (m : ω → Law α) (hg : q.map g = p) (h : B.record p X t m) :
    B.record q (X ∘ g) t (m ∘ g) := by
  intro i j z hi hj h1 h2
  subst p
  exact h _ _ z (q.mass_map_pos _ hi) (q.mass_map_pos _ hj) h1 h2

def doubles := ∀ {t : ℕ} {v : V}, B.near t v → B.near t (v+v)

def twice (v : V) := v+v

def twiceHom (V : Type) [AddCommGroup V] : V →+ V where
  toFun := twice
  map_zero' := zero_add _
  map_add' _x _y := add_add_add_comm _ _ _ _

theorem record_sum {β : Type} [Fintype β] {Z : ω → V}
    {a : ω → Law α} {b : ω → Law β} {s : ℕ}
    (ha : B.record p X t a) (hb : B.record p Z s b) :
    B.record p (fun i => X i + Z i) (t+s) (a ⋈ᵏ b) := by
  intro i j z hi hj h1 h2
  obtain ⟨ai,bi⟩ := ((a i).prod_pos (b i) _ _).mp h1
  obtain ⟨aj,bj⟩ := ((a j).prod_pos (b j) _ _).mp h2
  have he := B.triangle (ha i j _ hi hj ai aj) (hb i j _ hi hj bi bj)
  apply Eq.mp _ he
  congr 1
  dsimp only
  abel

theorem record_twice (hd : B.doubles) (k : ω → Law α)
    (hk : B.record p X t k) : B.record p (fun i => twice (X i)) t k := by
  intro i j z hi hj h1 h2
  have he := hd (hk i j z hi hj h1 h2)
  apply Eq.mp _ he
  congr 1
  dsimp only [twice]
  abel

end Balls
end Cyclic

end

/-! ## 69. The three reports for one binary digit -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α β γ : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β] [Fintype γ]

abbrev Inputs (ω σ : Type) := (ω × σ) × ω
abbrev Aux (ω σ : Type) := Inputs ω σ × (ω × ω)

def cSlot (z : Aux ω σ) := ((z.1.1.1,z.2.1),(z.2.2,z.1.2))
def dSlot (z : Aux ω σ) := (z.2.2,z.2.1)
def eSlot (z : Aux ω σ) := (z.1.1.2,z.2.1)

def masked (U : ω → V) (W : σ → V) (i : σ × ω) := W i.1 + U i.2
def digit (U : ω → V) (W : σ → V) (i : ω × σ) := U i.1 + twice (W i.2)

def stageLaw (p : Law ω) (q : Law σ) := ((p.prod q).prod p).prod (p.prod p)

variable (p : Law ω) (q : Law σ) (U : ω → V) (W : σ → V)

theorem law_cSlot : (stageLaw p q).map cSlot = (p.prod p).prod (p.prod p) := by
  apply Law.avg_ext
  intro f
  simp only [Law.avg_map,stageLaw,cSlot,Law.avg_prod,Law.avg_const]
  apply Law.avg_congr
  intro i _
  rw [Law.avg_swap]
  apply Law.avg_congr
  intro j _
  rw [Law.avg_swap]

theorem law_dSlot : (stageLaw p q).map dSlot = p.prod p := by
  apply Law.avg_ext
  intro f
  simp only [Law.avg_map,stageLaw,dSlot,Law.avg_prod,Law.avg_const]
  rw [Law.avg_swap]

theorem law_eSlot : (stageLaw p q).map eSlot = q.prod p := by
  apply Law.avg_ext
  intro f
  simp [stageLaw,eSlot]

omit [Fintype ω] [Fintype σ] in
theorem step_sum (i : Aux ω σ) :
    diff (diff U U) (diff U U) (cSlot i) +
      (diff U U (dSlot i) + twice (masked U W (eSlot i))) =
      masked U (digit U W) i.1 := by
  simp only [cSlot,dSlot,eSlot,masked,digit,diff,twice]
  abel

variable (B : Balls V) (t : ℕ)
    (c : (ω × ω) × (ω × ω) → Law α) (d : ω × ω → Law β) (e : σ × ω → Law γ)

def allMasks : Aux ω σ → Law (α × β × γ) :=
  (c ∘ cSlot) ⋈ᵏ (d ∘ dSlot) ⋈ᵏ (e ∘ eSlot)

theorem stage_cost :
    (stageLaw p q).IC (allMasks c d e) ≤
    ((p.prod p).prod (p.prod p)).IC c + ((p.prod p).IC d + (q.prod p).IC e) := by
  have h := (stageLaw p q).IC_together (c ∘ cSlot) ((d ∘ dSlot) ⋈ᵏ (e ∘ eSlot))
  have hh := h.trans (add_le_add le_rfl ((stageLaw p q).IC_together (d ∘ dSlot) (e ∘ eSlot)))
  rw [Law.IC_precomp,Law.IC_precomp,Law.IC_precomp,law_cSlot,law_dSlot,law_eSlot] at hh
  exact hh

theorem stage_record (s : ℕ) (hB : B.doubles)
    (hc : B.record ((p.prod p).prod (p.prod p)) (diff (diff U U) (diff U U)) t c)
    (hd : B.record (p.prod p) (diff U U) t d)
    (he : B.record (q.prod p) (masked U W) s e) :
    B.record (stageLaw p q) ((masked U (digit U W)) ∘ Prod.fst) (t+(t+s)) (allMasks c d e) := by
  let w := stageLaw p q
  have h₁ := B.record_pullback _ w _ t _ _ (law_cSlot p q) hc
  have h₂ := B.record_pullback _ w _ t _ _ (law_dSlot p q) hd
  have h₃ := B.record_pullback _ w _ s _ _ (law_eSlot p q) he
  have h₄ := B.record_twice _ _ _ hB _ h₃
  have hr := B.record_sum _ _ _ h₁ (B.record_sum _ _ _ h₂ h₄)
  apply B.record_congr _ _ _ hr
  intro i j
  simp only [Function.comp_apply,step_sum]

theorem stage_pin [Fintype H] (π : V →+ H) (hπ : B.reads π) (s : ℕ)
    (hd : B.record (p.prod p) (diff U U) t d)
    (he : B.record (q.prod p) (masked U W) s e)
    (i : Inputs ω σ) (hi : 0 < ((p.prod q).prod p).mass i) :
    (p.prod p).pin (fun j => allMasks c d e (i,j))
      (fun j => (π (U j.1),π (U j.2))) := by
  intro j j' hj hj' z h1 h2
  have get (w : ω × ω) (h : Law.gate (fun j => allMasks c d e (i,j)) w z) :
      0 < (d (w.2,w.1)).mass z.2.1 ∧ 0 < (e (i.1.2,w.1)).mass z.2.2 := by
    let k := d (w.2,w.1)
    let l := e (i.1.2,w.1)
    have h' := ((c (cSlot (i,w))).prod_pos (k.prod l) _ _).mp h
    exact (k.prod_pos l _ _).mp h'.2
  have g1 := get j h1
  have g2 := get j' h2
  have hq := ((p.prod_pos q _ _).mp (((p.prod q).prod_pos p _ _).mp hi).1).2
  have hpa := (p.prod_pos p _ _).mp hj
  have hpb := (p.prod_pos p _ _).mp hj'
  have hd' := hπ (hd _ _ z.2.1 ((p.prod_pos p _ _).mpr hpa.symm)
      ((p.prod_pos p _ _).mpr hpb.symm) g1.1 g2.1)
  have he' := hπ (he _ _ z.2.2 ((q.prod_pos p _ _).mpr ⟨hq,hpa.1⟩)
      ((q.prod_pos p _ _).mpr ⟨hq,hpb.1⟩) g1.2 g2.2)
  simp only [masked,map_sub, map_add,sub_eq_zero,add_right_inj] at he'
  simp only [diff,map_sub, sub_eq_zero,he',sub_left_inj] at hd'
  exact Prod.ext he' hd'

end Balls
end Cyclic

end

/-! ## 70. Iteration of the binary construction -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ α β γ : Type}
  [Fintype ω] [Fintype σ] [Fintype α] [Fintype β] [Fintype γ]

omit [AddCommGroup H] in
theorem aux_entropy [Fintype H] (p : Law ω) (Y : ω → H) :
    (p.prod p).ent (fun z => (Y z.1,Y z.2)) = 2*p.ent Y := by
  rw [Law.ent,p.independent_pair p Y Y,Law.prod_H,two_mul]
  rfl

def shortRecord (B : Balls V) (p : Law ω) (U : ω → V) (t : ℕ) (d : ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (k : ω → Law α), B.record p U t k ∧ p.IC k ≤ d

variable (B : Balls V) (p : Law ω) (q : Law σ) (U : ω → V) (W : σ → V)
  (π : V →+ H) (t : ℕ)

theorem step_record [Fintype H] (hπ : B.reads π) (hB : B.doubles)
    (s : ℕ) (b c₀ d₀ e₀ : ℝ) (hb : b ≤ p.ent (π ∘ U))
    (hc : B.shortRecord ((p.prod p).prod (p.prod p)) (diff (diff U U) (diff U U)) t c₀)
    (hd : B.shortRecord (p.prod p) (diff U U) t d₀)
    (he : B.shortRecord (q.prod p) (masked U W) s e₀) :
    B.shortRecord ((p.prod q).prod p) (masked U (digit U W)) (t+(t+s)) (c₀+d₀+e₀-2*b) := by
  obtain ⟨α,_,c,hc,hc'⟩ := hc
  obtain ⟨β,_,d,hd,hd'⟩ := hd
  obtain ⟨γ,_,e,he,he'⟩ := he
  let m := allMasks c d e
  let D := fun i : ω × ω => (π (U i.1),π (U i.2))
  have h := B.stage_record p q U W t c d e s hB hc hd he
  have hh := B.stage_pin p q U W t c d e π hπ s hd he
  have h1 := subtract_aux ((p.prod q).prod p) (p.prod p) m D hh
  have h2 := stage_cost p q c d e
  have h3 : (p.prod p).ent D = 2*p.ent (π ∘ U) := aux_entropy p (π ∘ U)
  refine ⟨α × β × γ,inferInstance,Law.margL (p.prod p) m,?_,?_⟩
  · exact B.erase_aux ((p.prod q).prod p) (p.prod p) (masked U (digit U W)) m _ h
  · rw [le_sub_iff_add_le,add_assoc c₀ d₀ e₀]
    have he₁ : 2*b ≤ (p.prod p).ent D :=
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq h3.symm
    exact ((add_le_add le_rfl he₁).trans h1).trans (h2.trans (add_le_add hc' (add_le_add hd' he')))

abbrev Seq (ω : Type) (n : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ τ => ω × τ) n

instance seqFin (ω : Type) [Fintype ω] (n : ℕ) : Fintype (Seq ω n) :=
  Nat.rec (motive := fun k => Fintype (Seq ω k)) (inferInstance : Fintype Unit)
    (fun i hi => @instFintypeProd ω (Seq ω i) inferInstance hi) n

def copies (p : Law ω) (n : ℕ) : Law (Seq ω n) :=
  Nat.rec (motive := fun k => Law (Seq ω k)) (Law.pure ()) (fun _ v => p.prod v) n

def binary (U : ω → V) (n : ℕ) : Seq ω n → V :=
  Nat.rec (motive := fun k => Seq ω k → V) (fun _ => 0) (fun _ w => digit U w) n

theorem binary_masked [Fintype H] (hπ : B.reads π) (hB : B.doubles)
    (b d : ℝ) (hb : b ≤ p.ent (π ∘ U))
    (hc : B.shortRecord ((p.prod p).prod (p.prod p)) (diff (diff U U) (diff U U)) t (b+d))
    (hd : B.shortRecord (p.prod p) (diff U U) t (b+d))
    (he : B.shortRecord p U t (b+d)) (j : ℕ) :
    B.shortRecord ((copies p j).prod p) (masked U (binary U j)) ((2*j+1)*t)
      (b+(2*(j:ℝ)+1)*d) := by
  induction j with
  | zero =>
    obtain ⟨α,_,k,hk,hk'⟩ := he
    let q := copies p 0
    have hp := q.prod_snd p
    refine ⟨α,inferInstance,k ∘ Prod.snd,?_,?_⟩
    · have e : masked U (binary U 0) = U ∘ (@Prod.snd (Seq ω 0) ω) := by
        funext i
        exact zero_add _
      rw [e, Nat.mul_zero,Nat.zero_add,Nat.one_mul]
      exact B.record_pullback _ _ _ t _ _ hp hk
    · rw [Law.IC_precomp,Law.prod_snd,Nat.cast_zero,mul_zero,zero_add,one_mul]
      exact hk'
  | succ j ih =>
    have h' := B.step_record p (copies p j) U (binary U j) π t hπ hB _ b _ _ _ hb hc hd ih
    rw [show (2*(j+1)+1)*t = t + (t + (2*j+1)*t) by ring,Nat.cast_succ,
      show b+(2*((j:ℝ)+1)+1)*d = b+d+(b+d)+(b+(2*(j:ℝ)+1)*d)-2*b by ring]
    exact h'

theorem binary_rate [Fintype H] (hπ : B.reads π) (hB : B.doubles)
    (b d : ℝ) (hb : b ≤ p.ent (π ∘ U))
    (hc : B.shortRecord ((p.prod p).prod (p.prod p)) (diff (diff U U) (diff U U)) t (b+d))
    (hd : B.shortRecord (p.prod p) (diff U U) t (b+d))
    (he : B.shortRecord p U t (b+d)) (j : ℕ) :
    B.rate (copies p j) (binary U j) ((2*j+1)*t) ≤ b+(2*(j:ℝ)+1)*d := by
  obtain ⟨α,_,k,hk,hk'⟩ := B.binary_masked p U π t hπ hB b d hb hc hd he j
  exact (B.rate_drop_fresh _ _ (binary U j) U _ _ hk).trans hk'

end Balls
end Cyclic

end

/-! ## 71. Signed integer combinations with bounded digit length -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ ι : Type}
  [Fintype ω] [Fintype σ] [Fintype ι]

variable {B : Balls V} {p : Law ω} {U : ω → V} {t : ℕ} {e : ℝ}

omit [Fintype ι] in
theorem moves.list {S : Finset ι} (v : ι → V) (h : ∀ i ∈ S, B.moves p U (v i) t e) :
    B.moves p U (∑ i ∈ S, v i) (S.card*t) (S.card*e) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty,Nat.cast_zero,zero_mul,zero_mul]
    exact moves.zero le_rfl
  | @insert x A hx ih =>
    have h' := (h x (mem_insert_self _ _)).step (ih (fun y hy => h y (mem_insert_of_mem hy)))
    rw [sum_insert hx,card_insert_of_notMem hx,Nat.cast_succ,Nat.add_mul,Nat.one_mul,
      add_mul,one_mul,Nat.add_comm _ t,add_comm (_*e) e]
    exact h'

omit [Fintype ω] in
theorem even_odd_sum (c : ι → ℕ) (v : ι → V) :
    (∑ i, c i • v i) =
      (∑ i, (c i%2) • v i) + twiceHom V (∑ i, (c i/2) • v i) := by
  rw [map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change _ = (c i%2) • v i + ((c i/2) • v i + (c i/2) • v i)
  rw [← add_smul,← add_smul]
  congr 1
  omega

theorem moves.binary_digits (hb : B.doubles) (he : 0 ≤ e) (v : ι → V)
    (hv : ∀ i, B.moves p U (v i) t e) (j : ℕ) (c : ι → ℕ) (hc : ∀ i, c i < 2^j) :
    B.moves (copies p j) (binary U j) (∑ i, c i • v i)
      (Fintype.card ι*j*t) ((Fintype.card ι:ℝ)*j*e) := by
  induction j generalizing c with
  | zero =>
    have hz : ∀ i, c i = 0 := fun i => Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (by have h' := hc i; rw [pow_zero] at h'; exact h'))
    simp only [hz,zero_smul,sum_const_zero,mul_zero,zero_mul,Nat.cast_zero]
    exact moves.zero le_rfl
  | succ j ih =>
    have h₁ : B.moves p U (∑ i, (c i%2) • v i) (Fintype.card ι*t) (Fintype.card ι*e) := by
      apply moves.list
      intro i _
      rcases Nat.mod_two_eq_zero_or_one (c i) with h|h
      · rw [h,zero_smul]; exact moves.zero he
      · rw [h,one_smul]; exact hv i
    have h₂ := ih (fun i => c i/2) (by
      intro i
      have hh := hc i
      rw [pow_succ] at hh
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hh)
    have h₃ := h₁.convolve (h₂.map (C := B) (twiceHom V) (fun _ hi => hb hi))
    rw [even_odd_sum c v, Nat.cast_succ,
      show Fintype.card ι*(j+1)*t = Fintype.card ι*t+Fintype.card ι*j*t by ring,
      show (Fintype.card ι:ℝ)*((j:ℝ)+1)*e =
        Fintype.card ι*e + (Fintype.card ι:ℝ)*j*e by ring]
    exact h₃

def words (X : σ → V) (S : σ → Prop) (s j : ℕ) (x : V) : Prop :=
  ∃ (a b : Fin s → σ) (c : Fin s → ℤ),
    (∀ i, S (a i) ∧ S (b i) ∧ (c i).natAbs < 2^j) ∧
      x = ∑ i, c i • (X (a i) - X (b i))

omit [Fintype σ] in
theorem words.movable (hb : B.doubles) (he : 0 ≤ e) {X : σ → V} {S : σ → Prop}
    (hv : ∀ a b, S a → S b → B.moves p U (X a-X b) t e)
    {s j : ℕ} {x : V} (hx : words X S s j x) :
    B.moves (copies p j) (binary U j) x (s*j*t) ((s:ℝ)*j*e) := by
  obtain ⟨a,b,c,h,hx'⟩ := hx
  let v := fun i => if 0 ≤ c i then X (a i)-X (b i) else X (b i)-X (a i)
  have h1 (i) : B.moves p U (v i) t e := by
    dsimp [v]
    split
    · exact hv _ _ (h i).1 (h i).2.1
    · exact hv _ _ (h i).2.1 (h i).1
  have hd := moves.binary_digits hb he v h1 j (fun i => (c i).natAbs) (fun i => (h i).2.2)
  rw [Fintype.card_fin] at hd
  have e' : x = ∑ i, (c i).natAbs • v i := by
    rw [hx']
    apply sum_congr rfl
    intro i _
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    dsimp only [v]
    split
    next he => rw [Int.natCast_natAbs,abs_of_nonneg he]
    next he =>
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge he),neg_smul,← smul_neg,neg_sub]
  rwa [e']

theorem binary_entropy [Fintype H] (π : V →+ H) (p : Law ω) (U : ω → V)
    (j : ℕ) (hj : 0 < j) : p.ent (π ∘ U) ≤ (copies p j).ent (π ∘ binary U j) := by
  cases j with
  | zero => omega
  | succ j =>
    let q := copies p j
    let Y := fun i => π (twice (binary U j i))
    have e : ((p.prod q).map (π ∘ digit U (binary U j))) =
        (p.map (π ∘ U)).conv (q.map Y) := by
      apply Law.avg_ext
      intro f
      simp [Y,digit,map_add]
    change _ ≤ ((p.prod q).map (π ∘ digit U (binary U j))).H
    rw [e]
    exact sub_nonneg.mp (Law.cost_nonneg _ _)

end Balls
end Cyclic

end

/-! ## 72. Compression for words of arbitrary prescribed bit length -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

set_option exponentiation.threshold 8100

theorem short_of_lt (B : Balls V) (p : Law ω) (U : ω → V) {t s : ℕ}
    (ht : s ≤ t) {b : ℝ} (h : B.rate p U s < b) : B.shortRecord p U t b := by
  obtain ⟨α,_,k,hk,hc⟩ := B.record_low p U s h
  exact ⟨α,inferInstance,k,B.record_mono _ _ _ hk ht,hc.le⟩

theorem small_term (k j : ℕ) (hk : 100000 ≤ volume k) (hj : (j:ℝ) ≤ volume k) :
    (2*(j:ℝ)+1)*allow k < bnd k := by
  unfold allow bnd
  have hp : 2*(j:ℝ)+1 ≤ 3*volume k := by linarith
  have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ 500*volume k^2 by positivity)
  linarith only [he,pow_pos (volume_pos k) 3]

theorem power_record [Fintype H] (B : Balls V) (π : V →+ H) (hπ : B.reads π)
    (hd : B.doubles) (p : Law ω) (X : ω → V) (hi : Function.Injective (π ∘ X))
    (k j : ℕ) (hk : 100000 ≤ volume k) (hj : (j:ℝ) ≤ volume k)
    (h : ∀ l ≤ 2, B.value p X (steps k+l) (expansion^(steps k+l)) < p.H+allow k) :
    let P := powerLaw p (steps k)
    let U := walk X (steps k)
    let t := expansion^(steps k+2)
    B.rate (copies P j) (binary U j) ((2*j+1)*t) < p.H + bnd k := by
  let n := steps k
  let P := powerLaw p n
  let U := walk X n
  let t := expansion^(n+2)
  have hone (l : ℕ) (hl : l ≤ 2) :
      B.shortRecord (powerLaw p (n+l)) (walk X (n+l)) t (p.H+allow k) :=
    B.short_of_lt _ _ (Nat.pow_le_pow_right (by unfold expansion; decide)
      (Nat.add_le_add_left hl n)) (h l hl)
  have hb : p.H ≤ P.ent (π ∘ U) := by
    rw [show π ∘ U = walk (π ∘ X) n from walk_map X π n]
    exact ent_walk p _ hi _
  have h₁ := B.binary_rate P U π t hπ hd p.H (allow k) hb
    (hone 2 le_rfl) (hone 1 (by decide)) (hone 0 (by decide)) j
  exact h₁.trans_lt (add_lt_add_right (small_term k j hk hj) _)

variable [Fintype H] [Nonempty ω]

theorem weighted (B : Balls V) (π : V →+ H) (hπ : B.reads π) (hd : B.doubles)
    (X : ω → V) (hi : Function.Injective (π ∘ X))
    (φ : ω × ω → α) (hφ : B.precise X φ 1) (L : ℝ) (hL : 1 ≤ L)
    (hu : Real.log (Fintype.card α) ≤ Real.log (Fintype.card ω)+L)
    (s j : ℕ) (hj : 0 < j) :
    ∃ (S : ω → Prop) (T : Finset V) (Q : ℕ),
      Real.exp (-(2002*L)) * Fintype.card ω ≤ ((univ.filter S).card:ℝ) ∧
      (Q:ℝ) ≤ (200000*(L+s+j))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, words X S s j z ∧ π z = 0) ∧
      ∀ z, words X S s j z → π z = 0 → B.spans T Q z := by
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hj' : (0:ℝ) ≤ j := Nat.cast_nonneg _
  obtain ⟨k,hk,hk'⟩ := choice (L+s+j) (by linarith)
  have h : 100000 ≤ volume k := by linarith
  have hv : (j:ℝ) ≤ volume k := by linarith
  have hw : (s:ℝ)*(j:ℝ) ≤ (volume k)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) hv hj' (volume_pos k).le
  obtain ⟨p,S,hS,h₁,h₂⟩ := B.walk_choice π X φ hπ hi hφ L hL k (by linarith) hu
  let n := steps k
  let t := expansion^n
  let t' := (2*j+1)*expansion^(n+2)
  let P := powerLaw p n
  let U := walk X n
  let R := copies P j
  let W := binary U j
  let D := {z | words X S s j z ∧ π z=0}
  have hr : B.rate R W t' < p.H+bnd k := B.power_record π hπ hd p X hi k j h hv h₂
  obtain ⟨β,_,l,hk₁,hk₂⟩ := B.record_low R W t' hr
  have hb : p.H ≤ P.ent (π ∘ U) := by
    rw [show π ∘ U = walk (π ∘ X) n from walk_map X π n]
    exact ent_walk p _ hi n
  have he : p.H ≤ R.ent (π ∘ W) := hb.trans (binary_entropy π P U j hj)
  have hc : R.IC l - R.ent (π ∘ W) ≤ bnd k := by linarith only [he,hk₂]
  have ho := err_pos k
  have h₃ (z) (hz : z ∈ D) :
      B.moves R W z (s*j*t) ((s:ℝ)*j*(4*error k)) :=
    words.movable hd (by positivity) h₁ hz.1
  have h₄ : (count k:ℝ)*((s:ℝ)*j*(4*error k)) ≤ 1/4 := by
    rw [mul_comm ((s:ℝ)*j)]
    apply le_trans _ (err_count k)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) (Nat.cast_nonneg _)
  obtain ⟨T,hT,hcT,hspan⟩ := compression π hπ hk₁ (bnd_pos k) hc
    (by positivity) D h₃ (fun _ hz => hz.2) (count k) h₄ (count_big k h)
  have he₁ : s*j ≤ (2^k)^2 := by unfold volume at hw; exact_mod_cast hw
  have he₂ : j ≤ 2^k := by unfold volume at hv; exact_mod_cast hv
  exact ⟨S,T,radius k,hS,radius_poly k _ hk',hcT.le.trans (count_radius k),
    fun _ hz => hT hz,fun z hw' he' => B.span_more (hspan _ ⟨hw',he'⟩) (prod_height k h he₁ he₂)⟩

end Balls
end Cyclic

end

/-! ## 73. Finite counting inequalities -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Counting
set_option autoImplicit false

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def num (P : X → Prop) : ℝ := ((univ.filter P).card:ℝ)

def size (X : Type) [Fintype X] : ℝ := Fintype.card X

theorem size_nonneg (X : Type) [Fintype X] : 0 ≤ size X := Nat.cast_nonneg _

theorem size_pos (X : Type) [Fintype X] [Nonempty X] : 0 < size X := by
  unfold size
  positivity

theorem size_prod (X Y : Type) [Fintype X] [Fintype Y] : size (X × Y) = size X * size Y := by
  simp [size,Fintype.card_prod]

theorem num_pos {P : X → Prop} {x : X} (h : P x) : 0 < num P := by
  unfold num
  exact_mod_cast card_pos.mpr (show (univ.filter P).Nonempty from ⟨x,by simp [h]⟩)

theorem num_nonneg (P : X → Prop) : 0 ≤ num P := Nat.cast_nonneg _

theorem num_le (P : X → Prop) : num P ≤ size X :=
  Nat.cast_le.mpr (card_le_univ _)

theorem num_sum (P : X → Prop) : num P = ∑ x, if P x then (1:ℝ) else 0 :=
  (sum_boole P univ).symm

theorem num_congr {P Q : X → Prop} (h : ∀ i, P i ↔ Q i) : num P = num Q :=
  congrArg num (funext fun i => propext (h i))

theorem num_mono {P Q : X → Prop} (h : ∀ i, P i → Q i) : num P ≤ num Q := by
  unfold num
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩

theorem num_split (P A : X → Prop) :
    num P = num (fun x => P x ∧ A x) + num (fun x => P x ∧ ¬ A x) := by
  rw [num_sum,num_sum,num_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases ha : A x <;> simp [ha]

theorem num_mul (P : X → Prop) (a : ℝ) :
    num P * a = ∑ x, if P x then a else 0 := by
  rw [num_sum,sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

theorem num_pairs (R : X → Y → Prop) :
    num (fun z : X × Y => R z.1 z.2) = ∑ x, num (R x) := by
  rw [num_sum,Fintype.sum_prod_type]
  simp only [num_sum]

theorem num_prod (P : X → Prop) (Q : Y → Prop) :
    num (fun z : X × Y => P z.1 ∧ Q z.2) = num P * num Q := by
  rw [num_pairs (fun i j => P i ∧ Q j),num_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h,num]

theorem num_rect (P : X → Prop) (R : X → Y → Prop) :
    num (fun z : X × Y => P z.1 ∧ R z.1 z.2) =
      ∑ i, if P i then num (R i) else 0 := by
  rw [num_pairs (fun i j => P i ∧ R i j)]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h,num]

theorem num_slice_bound (R : X → Y → Prop) (P : X → Prop) (c : ℝ)
    (h : ∀ i, P i → c ≤ num (R i)) :
    num P*c ≤ num (fun z : X × Y => R z.1 z.2) := by
  rw [num_mul,num_pairs]
  apply sum_le_sum
  intro i _
  split
  next hi => exact h i hi
  next => exact num_nonneg _

theorem num_inj {P : X → Prop} {Q : Y → Prop} (f : X → Y)
    (hf : ∀ x, P x → Q (f x))
    (hi : ∀ x y, P x → P y → f x = f y → x = y) : num P ≤ num Q := by
  unfold num
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn f
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _,hf _ (mem_filter.mp h).2⟩
  · intro i h j h'
    exact hi i j (mem_filter.mp h).2 (mem_filter.mp h').2

theorem num_range (P : X → Prop) (f : X → Y)
    (hi : ∀ x y, P x → P y → f x = f y → x = y) :
    num P ≤ size Y := (num_inj f (Q := fun _ => True) (fun _ _ => trivial) hi).trans (num_le _)

theorem sum_upper {P : X → Prop} {f : X → ℝ} (a b : ℝ)
    (h₀ : ∀ x, ¬ P x → f x ≤ a) (h₁ : ∀ x, P x → f x ≤ a+b) :
    ∑ x, f x ≤ size X*a + num P*b := by
  rw [num_mul, show size X*a = ∑ _ : X, a by simp [size,nsmul_eq_mul],← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  next h => exact h₁ x h
  next h => rw [add_zero]; exact h₀ x h

theorem good_point [Nonempty X] (f : X → ℝ) (a : ℝ) (h : size X*a ≤ ∑ x, f x) :
    ∃ x, a ≤ f x := by
  by_contra! he
  have ht := sum_lt_sum_of_nonempty (univ_nonempty (α:=X)) (fun i _ => he i)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  exact ht.not_ge h

end Counting
end Cyclic

end

/-! ## 74. Many four-edge walks between each retained pair -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Counting
set_option autoImplicit false

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def common (R : X → X → Prop) (a b y : X) : Prop := R a y ∧ R b y

def few (R : X → X → Prop) (d : ℝ) (a b : X) : Prop :=
  num (common R a b) < d^2 * size X/64

def neigh (R : X → X → Prop) (y x : X) := R x y

def poor (C : X → Prop) (F : X → X → Prop) (a b : X) := C a ∧ C b ∧ F a b

def prune (C : X → Prop) (F : X → X → Prop) (a : X) :=
  C a ∧ num (poor C F a) ≤ num C/4

def walk4 (R : X → X → Prop) (a b : X) (z : X × X × X) :=
  common R a z.1 z.2.1 ∧ common R b z.1 z.2.2

variable (R : X → X → Prop) (d : ℝ)
theorem count_neighbours :
    ∑ y, num (neigh R y) = num (fun z : X × X => R z.1 z.2) := by
  rw [num_pairs]
  simp only [neigh,num_sum]
  rw [sum_comm]
  congr

theorem poor_total (y : X) : (∑ a, num (poor (neigh R y) (few R d) a)) =
    ∑ a, ∑ b, if few R d a b then (if common R a b y then (1:ℝ) else 0) else 0 := by
  apply sum_congr rfl
  intro a _
  rw [num_sum]
  apply sum_congr rfl
  intro b _
  dsimp [poor,neigh,common]
  by_cases h : few R d a b <;> by_cases e : R a y <;> by_cases g : R b y <;> simp [h,e,g]

theorem sum_poor :
    (∑ y, ∑ a, num (poor (neigh R y) (few R d) a)) ≤ size X ^ 2 * (d^2*size X/64) := by
  simp_rw [poor_total]
  rw [sum_comm]
  have e : size X ^ 2 * (d^2*size X/64) = ∑ _a : X, ∑ _b : X, d^2*size X/64 := by
    simp only [sum_const,card_univ,nsmul_eq_mul,size]
    ring
  rw [e]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  by_cases h : few R d a b
  · simp only [h,if_true]
    rw [← num_sum]
    exact le_of_lt h
  · simp only [h,if_false,sum_const_zero]
    exact div_nonneg (mul_nonneg (sq_nonneg d) (size_nonneg X)) (by norm_num)

theorem neighbourhood [Nonempty X] (hd : 0 < d)
    (h : d*size X^2 ≤ num (fun z : X × X => R z.1 z.2)) :
    ∃ C : X → Prop, d*size X/2 ≤ num C ∧
      32*∑ a, num (poor C (few R d) a) ≤ num C^2 := by
  have hn := size_pos X
  rw [← count_neighbours] at h
  have e : (∑ y, num (neigh R y))^2 ≤ size X * ∑ y, num (neigh R y)^2 :=
    by simpa only [card_univ,size] using Fourier.sqsum (univ : Finset X) (fun y => num (neigh R y))
  have e₁ : d^2*size X^3 ≤ ∑ y, num (neigh R y)^2 := by
    apply le_of_mul_le_mul_left _ hn
    apply le_trans _ e
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
    exact le_of_eq (by ring)
  let f := fun y => num (neigh R y)^2 - 32*∑ a, num (poor (neigh R y) (few R d) a)
  have h₂ : size X * (d^2 * size X^2/2) ≤ ∑ y, f y := by
    unfold f
    rw [sum_sub_distrib,← mul_sum]
    linarith only [e₁,sum_poor R d]
  obtain ⟨y,hy⟩ := good_point _ _ h₂
  have hp : 0 ≤ ∑ a, num (poor (neigh R y) (few R d) a) :=
    sum_nonneg fun _ _ => num_nonneg _
  refine ⟨neigh R y,?_,?_⟩
  · unfold f at hy
    apply le_of_sq_le_sq _ (num_nonneg _)
    linarith only [hp,hy,sq_nonneg (d*size X)]
  · unfold f at hy
    linarith only [hy,sq_nonneg (d*size X)]

theorem prune_large (C : X → Prop) (F : X → X → Prop) (hc : 0 < num C)
    (h : 32*∑ a, num (poor C F a) ≤ num C^2) :
    num C/2 ≤ num (prune C F) := by
  let P := fun a => C a ∧ ¬ num (poor C F a) ≤ num C/4
  have e : num C = num (prune C F) + num P :=
    num_split C (fun a => num (poor C F a) ≤ num C/4)
  have h1 := num_slice_bound (poor C F) P (num C/4) (fun _ hi => (not_le.mp hi.2).le)
  rw [num_pairs] at h1
  apply le_of_mul_le_mul_right _ hc
  linarith only [h,h1,congrArg (fun t => t*num C) e,sq_nonneg (num C)]

theorem shared_large (C : X → Prop) (F : X → X → Prop) (a b : X) (ha : prune C F a)
    (hb : prune C F b) : num C/2 ≤ num (fun x => C x ∧ ¬F a x ∧ ¬F b x) := by
  have h₁ : num C ≤ num (fun x => C x ∧ ¬F a x ∧ ¬F b x) +
      num (poor C F a) + num (poor C F b) := by
    simp only [num_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases h : C x <;> by_cases e : F a x <;> by_cases g : F b x <;>
      simp [poor,ha.1,hb.1,h,e,g]
  linarith only [h₁,ha.2,hb.2]

theorem four_walks [Nonempty X] (hd : 0 < d)
    (h : d*size X^2 ≤ num (fun z : X × X => R z.1 z.2)) :
    ∃ S : X → Prop, d*size X/4 ≤ num S ∧
      ∀ a b, S a → S b → d^5*size X^3/16384 ≤ num (walk4 R a b) := by
  obtain ⟨C,hC,hp⟩ := neighbourhood R d hd h
  have hn := size_pos X
  have hc : 0 < num C := lt_of_lt_of_le (by positivity) hC
  let F := few R d
  let S := prune C F
  refine ⟨S,?_,?_⟩
  · exact le_trans (by linarith only [hC]) (prune_large C F hc hp)
  intro a b ha hb
  let T := fun x => C x ∧ ¬F a x ∧ ¬F b x
  have h1 : d*size X/4 ≤ num T := le_trans (by linarith only [hC]) (shared_large _ _ a b ha hb)
  let t := d^2*size X/64
  let R' := fun x (z : X × X) => common R a x z.1 ∧ common R b x z.2
  have hm (x) (hx : T x) : t^2 ≤ num (R' x) := by
    have hb1 : t ≤ num (common R a x) := not_lt.mp hx.2.1
    have hb2 : t ≤ num (common R b x) := not_lt.mp hx.2.2
    rw [show R' x = (fun z : X × X =>
      common R a x z.1 ∧ common R b x z.2) from rfl,num_prod,sq]
    exact mul_le_mul hb1 hb2 (by unfold t; positivity) (num_nonneg _)
  have hh := (mul_le_mul_of_nonneg_right h1 (sq_nonneg t)).trans (num_slice_bound R' T _ hm)
  apply le_trans _ hh
  unfold t
  exact le_of_eq (by ring)

end Counting
end Cyclic

end

/-! ## 75. Using witnesses for all four edges -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Counting
set_option autoImplicit false

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Path (X : Type) := X × X × X
abbrev Four (Y : Type) := (Y × Y) × (Y × Y)

variable (R : X → X → Y → Prop) (d : ℝ)

def edges (a b : X) := d*size X/2 ≤ num (R a b)

def matching (a b : X) (x : Path X) (s : Four Y) :=
  (R a x.2.1 s.1.1 ∧ R x.1 x.2.1 s.1.2) ∧
    (R x.1 x.2.2 s.2.1 ∧ R b x.2.2 s.2.2)

def available (a b : X) (s : Four Y) := ∃ x, matching R a b x s

def deterministic (R : X → X → Y → Prop) : Prop :=
  (∀ a b b' y, R a b y → R a b' y → b=b') ∧
  (∀ a a' b y, R a b y → R a' b y → a=a')

omit [Fintype X] [Fintype Y] in
theorem path_unique (h : deterministic R) {a b : X} {x x' : Path X} {s : Four Y}
    (hx : matching R a b x s) (hx' : matching R a b x' s) : x=x' := by
  have h1 := h.1 _ _ _ _ hx.1.1 hx'.1.1
  have h2 := h.2 _ _ _ _ hx.1.2 (h1.symm ▸ hx'.1.2)
  have h3 := h.1 _ _ _ _ hx.2.1 (h2.symm ▸ hx'.2.1)
  exact Prod.ext h2 (Prod.ext h1 h3)

variable [Nonempty X]

theorem edges_many (hd : 0 < d) (hs : ∀ a b, num (R a b) ≤ size X)
    (h : d*size X^3 ≤ num (fun z : (X × X) × Y => R z.1.1 z.1.2 z.2)) :
    (d/2)*size X^2 ≤ num (fun z : X × X => edges R d z.1 z.2) := by
  let P := fun z : X × X => edges R d z.1 z.2
  let f := fun z : X × X => num (R z.1 z.2)
  have hN := size_pos X
  have hh := sum_upper (P := P) (f := f) (d*size X/2) (size X)
    (fun z he => (lt_of_not_ge he).le)
    (fun z _ => le_add_of_nonneg_of_le (by positivity) (hs _ _))
  rw [size_prod] at hh
  rw [num_pairs (fun a : X × X => R a.1 a.2)] at h
  change d*size X^3 ≤ ∑ i, f i at h
  change _ ≤ num P
  apply le_of_mul_le_mul_right _ hN
  linarith only [h,hh]

omit [Nonempty X] in
theorem many_codes (a b : X) (x : Path X) (hr : walk4 (edges R d) a b x) (hd : 0 < d) :
    (d*size X/2)^4 ≤ num (matching R a b x) := by
  have e : num (matching R a b x) =
      (num (R a x.2.1) * num (R x.1 x.2.1)) * (num (R x.1 x.2.2) * num (R b x.2.2)) := by
    unfold matching
    rw [num_prod (fun z : Y × Y => R a _ z.1 ∧ R x.1 _ z.2)
      (fun z : Y × Y => R x.1 _ z.1 ∧ R b _ z.2),num_prod,num_prod]
  rw [e,show (d*size X/2)^4 = (d*size X/2*d*size X/2)*(d*size X/2*d*size X/2) by ring]
  have hp : 0 ≤ d*size X/2 := div_nonneg (mul_nonneg hd.le (size_nonneg _)) (by norm_num)
  have h1 := mul_le_mul hr.1.1 hr.1.2 hp (num_nonneg _)
  have h2 := mul_le_mul hr.2.2 hr.2.1 hp (num_nonneg _)
  have h3 := mul_le_mul h1 h2 (mul_nonneg hp hp) (mul_nonneg (num_nonneg _) (num_nonneg _))
  linarith only [h3]

theorem walk_codes (hd : 0 < d) (hdet : deterministic R)
    (hs : ∀ a b, num (R a b) ≤ size X)
    (h : d*size X^3 ≤ num (fun z : (X × X) × Y => R z.1.1 z.1.2 z.2)) :
    ∃ S : X → Prop, d*size X/8 ≤ num S ∧
      ∀ a b, S a → S b → d^9*size X^7/8388608 ≤ num (available R a b) := by
  obtain ⟨S,h1,h2⟩ := four_walks (edges R d) (d/2) (by positivity) (edges_many R d hd hs h)
  refine ⟨S,by linarith only [h1],?_⟩
  intro a b ha hb
  have ht := num_slice_bound (matching R a b) (walk4 (edges R d) a b)
    ((d*size X/2)^4) (fun x hx => many_codes R d a b x hx hd)
  have h₁ := (mul_le_mul_of_nonneg_right (h2 a b ha hb)
    (show 0 ≤ (d*size X/2)^4 by positivity)).trans ht
  have h₂ : num (fun z : Path X × Four Y => matching R a b z.1 z.2) ≤ num (available R a b) := by
    apply num_inj Prod.snd
    · exact fun z hz => ⟨z.1,hz⟩
    · rintro ⟨x,s⟩ ⟨y,t⟩ hx hy ht
      change s=t at ht
      subst t
      exact Prod.ext (path_unique R hdet hx hy) rfl
  exact (le_of_eq (by ring)).trans (h₁.trans h₂)

end Counting
end Cyclic

end

/-! ## 76. Selection of disjoint sets of witnesses -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Counting
set_option autoImplicit false

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def unique (R : X → Y → Prop) (S : Finset X) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ i, R a i → R b i → a=b

variable (R : X → Y → Prop)

omit [Fintype X] [Fintype Y] in
theorem insert_unique (x : X) (S : Finset X) (h : unique R S)
    (hx : ¬∃ a ∈ S, ∃ i, R x i ∧ R a i) : unique R (insert x S) := by
  intro a ha b hb i hu hv
  rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
  · exact ea.trans eb.symm
  · exact (hx ⟨b,hb',i,ea ▸ hu,hv⟩).elim
  · exact (hx ⟨a,ha',i,eb ▸ hv,hu⟩).elim
  · exact h a ha' b hb' i hu hv

theorem disjoint_selection (r : ℝ) (hr : 0 < r) (h : ∀ i, r ≤ num (R i)) :
    ∃ S : Finset X, S.card * r ≤ size Y ∧ ∀ x, ∃ a : S, ∃ y, R x y ∧ R a.val y := by
  let U := (univ : Finset X).powerset.filter (unique R)
  have hu : U.Nonempty := ⟨∅,by simp [U,unique]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image U Finset.card hu
  have hs : unique R S := (mem_filter.mp hS).2
  refine ⟨S,?_,?_⟩
  · let D := fun i : X => i ∈ S
    have he : num D = S.card := by
      unfold num D
      congr 2
      ext
      simp
    rw [← he]
    let F := fun i y => i ∈ S ∧ R i y
    have h1 (i) (hi : D i) : r ≤ num (F i) := by simpa [F,show i ∈ S from hi] using h i
    apply le_trans (num_slice_bound F D r h1)
    apply num_range _ Prod.snd
    rintro ⟨i,y⟩ ⟨j,z⟩ hi hj he
    change y=z at he
    subst z
    exact Prod.ext (hs i hi.1 j hj.1 y hi.2 hj.2) rfl
  · intro x
    suffices e : ∃ a ∈ S, ∃ i, R x i ∧ R a i by
      obtain ⟨a,ha,h'⟩ := e
      exact ⟨⟨a,ha⟩,h'⟩
    by_contra hx
    have xnot : x ∉ S := by
      intro hxS
      have hne := lt_of_lt_of_le hr (h x)
      unfold num at hne
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter (R x)).card by exact_mod_cast hne)
      exact hx ⟨x,hxS,i,(mem_filter.mp hi).2,(mem_filter.mp hi).2⟩
    have hins : insert x S ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), insert_unique R x S hs hx⟩
    have hh := hmax _ hins
    rw [card_insert_of_notMem xnot] at hh
    omega

end Counting
end Cyclic

end

/-! ## 77. Turning many additive quadruples into finite reports -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

open Counting

variable (B : Balls V) (X : ω → V) (π : V →+ H)
def reps (a b : ω) (z : ω × ω) := B.near 1 (X a - X b - (X z.1-X z.2))

def energy := num (fun z : (ω × ω) × ω × ω => B.reps X z.1.1 z.1.2 z.2)

omit [Fintype ω] in
theorem horizontal (hπ : B.reads π) (a b : ω) (z : ω × ω) (h : B.reps X a b z) :
    π (X a) - π (X b) = π (X z.1) - π (X z.2) := by
  have hh := hπ h
  rw [map_sub,map_sub,map_sub,sub_eq_zero] at hh
  exact hh

omit [Fintype ω] in
theorem reps_det (hπ : B.reads π) (hi : Function.Injective (π ∘ X)) :
    deterministic (B.reps X) := by
  constructor
  · intro a b b' z h h'
    have e := (B.horizontal X π hπ _ _ _ h).trans (B.horizontal X π hπ _ _ _ h').symm
    exact hi (sub_right_inj.mp e)
  · intro a a' b z h h'
    have e := (B.horizontal X π hπ _ _ _ h).trans (B.horizontal X π hπ _ _ _ h').symm
    exact hi (sub_left_inj.mp e)

theorem reps_le (hπ : B.reads π) (hi : Function.Injective (π ∘ X)) (a b : ω) :
    num (B.reps X a b) ≤ size ω := by
  apply num_range _ Prod.fst
  intro i j h h' he
  have e := (B.horizontal X π hπ _ _ _ h).symm.trans (B.horizontal X π hπ _ _ _ h')
  rw [he] at e
  exact Prod.ext he (hi (sub_right_inj.mp e))

def signatureVal (X : ω → V) (z : Four (ω × ω)) : V :=
  diff X X z.1.1 - diff X X z.1.2 + (diff X X z.2.1 - diff X X z.2.2)

omit [Fintype ω] in
theorem signature_good (a b : ω) (s : Four (ω × ω))
    (h : available (B.reps X) a b s) :
    B.near 4 (X a-X b-signatureVal X s) := by
  obtain ⟨z,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  have hh := B.triangle (B.minus h₁ h₂) (B.minus h₃ h₄)
  apply Eq.mp _ hh
  congr 1
  dsimp [signatureVal,diff]
  abel

omit [Fintype ω] in
theorem same_signature (a b a' b' : ω) (s : Four (ω × ω))
    (h : available (B.reps X) a b s) (h' : available (B.reps X) a' b' s) :
    B.near 8 (X a-X b-(X a'-X b')) :=
  B.join (B.signature_good X _ _ s h) (B.symm (B.signature_good X _ _ s h'))

theorem make_codes [Nonempty ω] (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
    (δ : ℝ) (hd : 0 < δ) (he : δ*size ω^3 ≤ B.energy X) :
    ∃ (S : ω → Prop) (α : Type) (_ : Fintype α)
      (φ : (Subtype S) × (Subtype S) → α),
        δ*size ω/8 ≤ num S ∧ size α * δ^9 ≤ 8388608 * size ω ∧
        B.precise (fun i : Subtype S => X i.val) φ 16 := by
  obtain ⟨S,hs,h⟩ := walk_codes (B.reps X) δ hd (B.reps_det X π hπ hi)
    (B.reps_le X π hπ hi) he
  let A := Subtype S
  let R := fun i : A × A => available (B.reps X) i.1.val i.2.val
  have hn := size_pos ω
  obtain ⟨D,hD,hw⟩ := disjoint_selection R (δ^9*size ω^7/8388608) (by positivity)
    (fun z => h _ _ z.1.property z.2.property)
  choose f g hf using hw
  refine ⟨S, ↥D,inferInstance,f,hs,?_,?_⟩
  · have ht : size (Four (ω × ω)) = size ω^8 := by
      unfold Four
      simp only [size_prod]
      ring
    rw [ht] at hD
    rw [size,Fintype.card_coe]
    apply le_of_mul_le_mul_right _ (pow_pos hn 7)
    linarith only [hD]
  · intro i j hij
    have hc (z : A × A) :
        B.near 8 (X z.1.val-X z.2.val-(X (f z).val.1.val-X (f z).val.2.val)) :=
      B.same_signature X _ _ _ _ (g z) (hf z).1 (hf z).2
    have h₁ := hc i
    rw [hij] at h₁
    exact B.join h₁ (B.symm (hc j))

def scaled (c : ℕ) : Balls V where
  near t := B.near (c*t)
  zero _ := B.zero _
  inv := B.inv
  mono h := B.mono (Nat.mul_le_mul_left c h)
  triangle := by
    intro s t x y hx hy
    rw [mul_add]
    exact B.triangle hx hy

theorem scaled_reads (c : ℕ) (h : B.reads π) : (B.scaled c).reads π :=
  fun hx => h hx

theorem scaled_doubles (c : ℕ) (h : B.doubles) : (B.scaled c).doubles :=
  fun hx => h hx

theorem scaled_spans (c : ℕ) (T : Finset V) (t : ℕ) (v : V) :
    (B.scaled c).spans T t v = B.spans T (c*t) v := rfl

theorem subsize (S : ω → Prop) [Fintype (Subtype S)] :
    size (Subtype S) = num S := by
  unfold size num
  rw [Fintype.card_subtype S]

theorem transfer (S : ω → Prop) (T : Subtype S → Prop) :
    ∃ A : ω → Prop, num A = num T ∧
      ∀ i, A i ↔ ∃ j : Subtype S, T j ∧ j.val=i := by
  let A := fun i => ∃ j : Subtype S, T j ∧ j.val=i
  refine ⟨A,?_,fun _ => Iff.rfl⟩
  unfold num
  rw [← card_image_of_injective (univ.filter T) (f:=@Subtype.val ω S) Subtype.val_injective]
  congr 2
  ext i
  simp [A]

end Balls
end Cyclic

end

/-! ## 78. Quantitative bounds on the report alphabet -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

open Counting

theorem mass_codes {K n N M : ℝ} (hk : 2 ≤ K) (hn : 0 < n) (hm : 0 < M)
    (hc : 1/K*n/8 ≤ N) (hs : M*(1/K)^9 ≤ 8388608*n) :
    Real.exp (-(4*Real.log K))*n ≤ N ∧ Real.log M ≤ Real.log N + 36*Real.log K := by
  have h : 0 < K := by linarith
  have h1 : 0 < N := lt_of_lt_of_le (by positivity) hc
  have h2 : (8:ℝ) ≤ K^3 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hk 3)
  have h3 : (8388608:ℝ) ≤ K^23 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hk 23)
  have h4 : n ≤ N * K^4 := by
    have he : n ≤ N * K * 8 := by
      field_simp at hc
      linarith only [hc]
    rw [show K^4=K* K^3 by ring,← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  constructor
  · rw [Real.exp_neg,show (4:ℝ)*Real.log K = Real.log (K^4) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact h4
  · have ht : M ≤ 8388608*n*K^9 := by rwa [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hs
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul h3 h4 hn.le (pow_nonneg h.le _)) (pow_nonneg h.le 9)
    have he : M ≤ N*K^36 := (ht.trans hu).trans_eq (by ring)
    have e := Real.log_le_log hm he
    rw [Real.log_mul h1.ne' (by positivity),Real.log_pow] at e
    norm_num at e
    exact e

theorem lift_code [Nonempty ω] (B : Balls V) (π : V →+ H) (hπ : B.reads π)
    (X : ω → V) (hi : Function.Injective (π ∘ X))
    (K : ℝ) (hk : 2 ≤ K) (he : size ω^3/K ≤ B.energy X) :
    ∃ (S : ω → Prop) (_ : Nonempty (Subtype S)) (α : Type) (_ : Fintype α)
      (φ : (Subtype S) × (Subtype S) → α),
      Real.exp (-(4*Real.log K))*size ω ≤ num S ∧
      Real.log (size α) ≤ Real.log (num S) + 36*Real.log K ∧
      (B.scaled 16).precise (fun i : Subtype S => X i.val) φ 1 := by
  have h0 : 0 < 1/K := by exact one_div_pos.mpr (by linarith)
  obtain ⟨S,α,inst,φ,h1,h2,h3⟩ :=
    B.make_codes X π hπ hi (1/K) h0 (by rw [one_div,inv_mul_eq_div]; exact he)
  have hN : 0 < num S := lt_of_lt_of_le
    (div_pos (mul_pos h0 (size_pos _)) (by norm_num)) h1
  have hs : Nonempty (Subtype S) := by
    unfold num at hN
    have hpos : 0 < (univ.filter S).card := by exact_mod_cast hN
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact ⟨⟨x,(mem_filter.mp hx).2⟩⟩
  have : Nonempty α := Nonempty.map φ inferInstance
  obtain ⟨h₁,h₂⟩ := mass_codes hk (size_pos ω) (size_pos α) h1 h2
  exact ⟨S,hs,α,inst,φ,h₁,h₂,h3⟩

theorem sub_mass {K : ℝ} (S : ω → Prop) (T : Subtype S → Prop)
    (h : Real.exp (-(4*Real.log K))*size ω ≤ num S)
    (h' : Real.exp (-(2002*(36*Real.log K))) * Fintype.card (Subtype S) ≤
      ((univ.filter T).card:ℝ)) :
    Real.exp (-(72076*Real.log K))*size ω ≤ num T := by
  change Real.exp _ * size (Subtype S) ≤ num T at h'
  rw [subsize] at h'
  apply le_trans _ ((mul_le_mul_of_nonneg_left h
    (Real.exp_pos (-(2002*(36*Real.log K)))).le).trans h')
  rw [← mul_assoc,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

variable {V' : Type} [AddCommGroup V']

omit [Fintype ω] in
theorem recover_words (X : ω → V') (S : ω → Prop) (T : Subtype S → Prop)
    (A : ω → Prop) (ht : ∀ i, A i ↔ ∃ j : Subtype S, T j ∧ j.val = i)
    (z : V') (s j : ℕ) :
    words (fun i : Subtype S => X i.val) T s j z ↔ words X A s j z := by
  constructor
  · rintro ⟨a,b,c,h,hz⟩
    exact ⟨fun i => (a i).val,fun i => (b i).val,c,fun i =>
      ⟨(ht _).mpr ⟨a i,(h i).1,rfl⟩,(ht _).mpr ⟨b i,(h i).2.1,rfl⟩,(h i).2.2⟩,hz⟩
  · rintro ⟨a,b,c,h,hz⟩
    choose a' ha ea using fun i => (ht _).mp (h i).1
    choose b' hb eb using fun i => (ht _).mp (h i).2.1
    exact ⟨a',b',c,fun i => ⟨ha i,hb i,(h i).2.2⟩,by simpa only [ea,eb] using hz⟩

end Balls
end Cyclic

end

/-! ## 79. The two compressions from approximate energy -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω σ : Type}
  [Fintype ω] [Fintype σ]

open Counting

variable [Fintype H] [Nonempty ω] {W : Type} [AddCommGroup W]
set_option exponentiation.threshold 8100

theorem on_differences (B : Balls V) (C : Balls W) (π : V →+ H) (hπ : B.reads π)
    (f : V →+ W) (hf : ∀ t v, B.near t v → C.near t (f v))
    (X : ω → V) (hi : Function.Injective (π ∘ X))
    (Z : ω → σ) (hz : determines Z (f ∘ X))
    (K : ℝ) (hk : 2 ≤ K) (he : size ω^3/K ≤ B.energy X) :
    ∃ (A : ω → Prop) (x₀ : ω) (T : Finset W) (Q : ℕ),
      Real.exp (-(72076*Real.log K))*size ω ≤ num A ∧ A x₀ ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + Real.log (size σ)))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, ∃ i, A i ∧ f (X i) - f (X x₀) = z) ∧
      ∀ i, A i → C.spans T (16*Q) (f (X i) - f (X x₀)) := by
  obtain ⟨S,hS,α,_,φ,hs,hc,hφ⟩ := B.lift_code π hπ X hi K hk he
  let y := fun i : Subtype S => X i.val
  let z := fun i : Subtype S => Z i.val
  have hπ' : (B.scaled 16).reads π := B.scaled_reads π 16 hπ
  have hz' : determines z (f ∘ y) := fun i j h => hz i.val j.val h
  have h₁ : Function.Injective (π ∘ y) := fun _ _ e => Subtype.ext (hi e)
  rw [← subsize] at hc
  have hl : 1 ≤ 36*Real.log K := by linarith [Fourier.log_two hk]
  obtain ⟨D,x,T,Q,hD,hx,hQ,hT,hg,hf'⟩ :=
    (B.scaled 16).plain (C.scaled 16) π hπ' f (fun _ _ => hf _ _)
      y h₁ z hz' φ hφ (36*Real.log K) hl hc
  obtain ⟨A,ha,hh⟩ := transfer S D
  refine ⟨A,x.val,T,Q,?_,(hh _).mpr ⟨x,hx,rfl⟩,hQ,hT,?_,?_⟩
  · rw [ha]
    exact sub_mass S D hs hD
  · intro w hw
    obtain ⟨i,hi₀,e⟩ := hg w hw
    exact ⟨i.val,(hh _).mpr ⟨i,hi₀,rfl⟩,e⟩
  · intro i hA
    obtain ⟨j,hj,rfl⟩ := (hh i).mp hA
    exact hf' j hj

theorem on_relations (B : Balls V) (π : V →+ H) (hπ : B.reads π) (hd : B.doubles)
    (X : ω → V) (hi : Function.Injective (π ∘ X))
    (K : ℝ) (hk : 2 ≤ K) (he : size ω^3/K ≤ B.energy X)
    (s j : ℕ) (hj : 0 < j) :
    ∃ (A : ω → Prop) (T : Finset V) (Q : ℕ),
      Real.exp (-(72076*Real.log K))*size ω ≤ num A ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + s+j))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, words X A s j z ∧ π z = 0) ∧
      ∀ z, words X A s j z → π z = 0 → B.spans T (16*Q) z := by
  obtain ⟨S,hS,α,_,φ,hs,hc,hφ⟩ := B.lift_code π hπ X hi K hk he
  let y := fun i : Subtype S => X i.val
  have hπ' : (B.scaled 16).reads π := B.scaled_reads π 16 hπ
  have h₁ : Function.Injective (π ∘ y) := fun _ _ e => Subtype.ext (hi e)
  rw [← subsize] at hc
  have hl : 1 ≤ 36*Real.log K := by linarith [Fourier.log_two hk]
  obtain ⟨D,T,Q,hD,hQ,hT,hg,hf⟩ := (B.scaled 16).weighted π hπ'
    (B.scaled_doubles 16 hd) y h₁ φ hφ (36*Real.log K) hl hc s j hj
  obtain ⟨A,ha,hh⟩ := transfer S D
  refine ⟨A,T,Q,?_,hQ,hT,?_,?_⟩
  · rw [ha]
    exact sub_mass S D hs hD
  · intro w hw
    exact ⟨(recover_words X S D A hh w s j).mp (hg _ hw).1,(hg _ hw).2⟩
  · intro z hz hπz
    exact hf z ((recover_words X S D A hh z s j).mpr hz) hπz

end Balls
end Cyclic

end

/-! ## 80. Projection to vertical coordinates -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

open Counting
set_option exponentiation.threshold 8100

def graph (B : Balls V) (H : Type) [AddCommGroup H] : Balls (H × V) where
  near t x := x.1 = 0 ∧ B.near t x.2
  zero t := ⟨rfl,B.zero _⟩
  inv := fun h => ⟨by simp [h.1], B.inv h.2⟩
  mono := fun h h' => ⟨h'.1,B.mono h h'.2⟩
  triangle := fun hx hy => ⟨by simp [hx.1,hy.1],B.triangle hx.2 hy.2⟩

def xy (x : ω → H) (f : ω → V) (i : ω) := (x i,f i)

def quadruples (B : Balls V) (x : ω → H) (f : ω → V) :=
  num (fun z : (ω × ω) × (ω × ω) =>
    x z.1.1 - x z.1.2 = x z.2.1 - x z.2.2 ∧
    B.near 1 ((f z.1.1 - f z.1.2) - (f z.2.1 - f z.2.2)))

theorem graph_energy (B : Balls V) (x : ω → H) (f : ω → V) :
    (B.graph H).energy (xy x f) = B.quadruples x f := by
  apply num_congr
  intro i
  simp only [reps,xy,graph,Prod.fst_sub,Prod.snd_sub,sub_eq_zero]

def relation (x : ω → H) (f : ω → V) (A : ω → Prop) (s j : ℕ) (v : V) : Prop :=
  ∃ (a b : Fin s → ω) (c : Fin s → ℤ),
    (∀ i, A (a i) ∧ A (b i) ∧ (c i).natAbs < 2^j) ∧
    ∑ i, c i • (x (a i) - x (b i)) = 0 ∧ v = ∑ i, c i • (f (a i) - f (b i))

omit [Fintype ω] in
theorem relation_iff (x : ω → H) (f : ω → V) (A : ω → Prop) (s j : ℕ) (v : H × V)
    (hv : v.1 = 0) :
    relation x f A s j v.2 ↔ words (xy x f) A s j v := by
  constructor
  · rintro ⟨a,b,c,h,e,ev⟩
    refine ⟨a,b,c,h,Prod.ext ?_ ?_⟩
    · simpa only [Prod.fst_sum,Prod.smul_fst,Prod.fst_sub,xy,hv] using e.symm
    · simpa only [Prod.snd_sum,Prod.smul_snd,Prod.snd_sub,xy] using ev
  · rintro ⟨a,b,c,h,e⟩
    refine ⟨a,b,c,h,?_,?_⟩
    · have h' := congrArg Prod.fst e
      simpa only [Prod.fst_sum,Prod.smul_fst,Prod.fst_sub,xy,hv] using h'.symm
    · have h' := congrArg Prod.snd e
      simpa only [Prod.snd_sum,Prod.smul_snd,Prod.snd_sub,xy] using h'

theorem project_span (B : Balls V) (T : Finset (H × V)) (ht : ∀ z ∈ T, z.1 = 0)
    (t : ℕ) (v : H × V) (h : (B.graph H).spans T t v) :
    B.spans (T.image Prod.snd) t v.2 := by
  obtain ⟨a,ha,b,hb,h⟩ := h
  refine ⟨a.image Prod.snd,image_mono _ ha,b.image Prod.snd,image_mono _ hb,?_⟩
  have e (C : Finset (H × V)) (hc : C ⊆ T) :
      total (C.image Prod.snd) = (total C).2 := by
    unfold total
    rw [Prod.snd_sum,sum_image]
    exact fun x hx y hy hh => Prod.ext ((ht x (hc hx)).trans (ht y (hc hy)).symm) hh
  rw [e a ha,e b hb]
  exact h.2

variable [Fintype H] [Nonempty ω]

theorem graph_plain (B : Balls V) (x : ω → H) (f : ω → V) (hi : Function.Injective x)
    (K : ℝ) (hk : 2 ≤ K) (he : size ω^3/K ≤ B.quadruples x f) :
    ∃ (A : ω → Prop) (i₀ : ω) (T : Finset V) (Q : ℕ),
      Real.exp (-(72076*Real.log K))*size ω ≤ num A ∧ A i₀ ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + Real.log ((univ.image f).card:ℝ)))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, ∃ i, A i ∧ f i - f i₀ = z) ∧
      ∀ i, A i → B.spans T (16*Q) (f i - f i₀) := by
  rw [← graph_energy] at he
  let D := univ.image f
  let Z : ω → ↥D := fun i => ⟨f i,mem_image_of_mem _ (mem_univ i)⟩
  have hz : determines Z ((AddMonoidHom.snd H V) ∘ xy x f) :=
    fun _ _ h => congrArg Subtype.val h
  have e := (B.graph H).on_differences B (AddMonoidHom.fst _ _) (fun h => h.1)
    (AddMonoidHom.snd _ _) (fun _ _ h => h.2) (xy x f) hi Z hz K hk he
  rw [show size ↥D = (D.card:ℝ) by rw [size,Fintype.card_coe]] at e
  exact e

theorem graph_weighted (B : Balls V) (hd : B.doubles)
    (x : ω → H) (f : ω → V) (hi : Function.Injective x)
    (K : ℝ) (hk : 2 ≤ K) (he : size ω^3/K ≤ B.quadruples x f)
    (s j : ℕ) (hj : 0 < j) :
    ∃ (A : ω → Prop) (T : Finset V) (Q : ℕ),
      Real.exp (-(72076*Real.log K))*size ω ≤ num A ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + s+j))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, relation x f A s j z) ∧
      ∀ z, relation x f A s j z → B.spans T (16*Q) z := by
  rw [← graph_energy] at he
  have hd' : (B.graph H).doubles := fun h => ⟨by simp [h.1],hd h.2⟩
  obtain ⟨A,T,Q,hA,hQ,hT,hg,hf⟩ :=
    (B.graph H).on_relations (AddMonoidHom.fst _ _) (fun h => h.1)
      hd' (xy x f) hi K hk he s j hj
  have ht : ∀ z ∈ T, z.1 = 0 := fun _ hz => (hg _ hz).2
  refine ⟨A,T.image Prod.snd,Q,hA,hQ,card_image_le.trans hT,?_,?_⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (relation_iff x f A s j v (ht _ hv)).mpr (hg _ hv).1
  · intro z hz
    exact B.project_span T ht (16*Q) (0,z)
      (hf (0,z) ((relation_iff x f A s j (0,z) rfl).mp hz) rfl)

end Balls
end Cyclic

end

/-! ## 81. Counting mixed differences -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Counting
set_option autoImplicit false

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem sum_squares (f : X → ℝ) :
    (∑ x, f x)^2 ≤ size X*∑ x, (f x)^2 := by
  simpa only [size,card_univ] using Fourier.sqsum (univ : Finset X) f

theorem collisions (f : X → Y → Prop) :
    num (fun z : X × Y => f z.1 z.2)^2 ≤
      size X * num (fun z : X × Y × Y => f z.1 z.2.1 ∧ f z.1 z.2.2) := by
  rw [num_pairs,num_pairs (fun x (y : Y × Y) => f x y.1 ∧ f x y.2)]
  simp only [num_prod,← pow_two]
  exact sum_squares (fun x => num (f x))

theorem four_cycles (R : X → X → Prop) (b : ℝ) (hb : 0 < b) [Nonempty X]
    (h : b*size X^2 ≤ num (fun z : X × X => R z.1 z.2)) :
    b^4 * size X^4 ≤
      num (fun z : (X × X) × X × X =>
        (R z.1.1 z.2.1 ∧ R z.1.2 z.2.1) ∧ (R z.1.1 z.2.2 ∧ R z.1.2 z.2.2)) := by
  let F := fun u x => R x u
  have hx := size_pos X
  have h1 : b*size X^2 ≤ num (fun z : X × X => F z.1 z.2) := by
    rw [num_pairs (fun i => F i),show F = neigh R from rfl,count_neighbours]
    exact h
  let D := fun z : X × X => fun u => R z.1 u ∧ R z.2 u
  have h2 : num (fun z : X × X × X => F z.1 z.2.1 ∧ F z.1 z.2.2) =
      num (fun z : (X × X) × X => D z.1 z.2) := by
    simp only [num_sum,Fintype.sum_prod_type,F,D]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have h3 := (pow_le_pow_left₀ (by positivity) h1 2).trans (collisions F)
  rw [h2] at h3
  have h4 : b^2 * size X^3 ≤ num (fun z : (X × X) × X => D z.1 z.2) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [h3]
  have h5 := (pow_le_pow_left₀ (by positivity) h4 2).trans (collisions D)
  rw [size_prod] at h5
  apply le_of_mul_le_mul_left _ (mul_pos hx hx)
  dsimp only [D] at h5
  linarith only [h5]

theorem collision_values (f : X → Y) [Nonempty X] :
    size X^2 ≤ size Y * num (fun z : X × X => f z.1=f z.2) := by
  let R := fun y x => f x = y
  have e : num (fun z : Y × X => R z.1 z.2) = size X := by
    simp only [num_sum,Fintype.sum_prod_type,R]
    rw [sum_comm]
    simp [size]
  have h := collisions R
  rw [e] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (size_nonneg _)
  apply num_inj Prod.snd
  · exact fun _ h => h.1.trans h.2.symm
  · intro x y h h' he
    have hh : f x.2.1 = x.1 := h.1
    rw [he] at hh
    exact Prod.ext (hh.symm.trans h'.1) he

end Counting
end Cyclic

end

/-! ## 82. The fixed-total sum condition -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {ω α : Type}
  [Fintype ω] [Fintype α]

open Counting

variable (B : Balls V) (A : H → Prop) (F : H → V)

def inQuad (z : (H × H) × (H × H)) :=
  A z.1.1 ∧ A z.1.2 ∧ A z.2.1 ∧ A z.2.2 ∧ z.1.1-z.1.2 = z.2.1-z.2.2 ∧
    B.near 1 ((F z.1.1-F z.1.2) - (F z.2.1-F z.2.2))

def rectMap (z : (H × H) × H × H) :=
  (((z.1.1-z.2.1,z.1.2-z.2.1),(z.1.1-z.2.2,z.1.2-z.2.2)),z.2.1)

theorem rect_inj :
    Function.Injective (rectMap (H := H)) := by
  rintro ⟨⟨a,b⟩,u,v⟩ ⟨⟨a',b'⟩,u',v'⟩ e
  simp only [rectMap,Prod.mk.injEq] at e
  obtain ⟨⟨⟨ha,hb⟩,⟨hv,_⟩⟩,rfl⟩ := e
  have e₁ := sub_left_inj.mp ha
  have e₂ := sub_left_inj.mp hb
  rw [e₁] at hv
  rw [e₁,e₂,sub_right_inj.mp hv]

theorem rect_equation (G J : H → V) (s a b u v : H)
    (h₁ : B.near 1 (F (a-u)+G u+J (s-(a-u)-u)))
    (h₂ : B.near 1 (F (b-u)+G u+J (s-(b-u)-u)))
    (h₃ : B.near 1 (F (a-v)+G v+J (s-(a-v)-v)))
    (h₄ : B.near 1 (F (b-v)+G v+J (s-(b-v)-v))) :
    B.near 4 ((F (a-u)-F (b-u))-(F (a-v)-F (b-v))) := by
  have e (i j : H) : s-(i-j)-j=s-i := by abel
  simp only [e] at h₁ h₂ h₃ h₄
  apply Eq.mp _ (B.minus (B.minus h₁ h₂) (B.minus h₃ h₄))
  congr 1
  abel

variable [Fintype H]

theorem num_erase_subtype [Nonempty (Subtype A)] :
    num (B.inQuad A F) ≤ B.quadruples (fun i : Subtype A => i.val) (fun i => F i.val) := by
  have h (i : H) : ∃ j : Subtype A, A i → j.val=i := by
    by_cases ha : A i
    · exact ⟨⟨i,ha⟩,fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _,fun hh => (ha hh).elim⟩
  choose r hr using h
  apply num_inj (fun z => ((r z.1.1,r z.1.2),(r z.2.1,r z.2.2)))
  · rintro z ⟨ha,hb,hc,hd,e,h⟩
    simp only [hr _ ha,hr _ hb,hr _ hc,hr _ hd]
    exact ⟨e,h⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨a',b'⟩,c',d'⟩ ⟨ha,hb,hc,hd,_⟩ ⟨ha',hb',hc',hd',_⟩ he
    have he' := congrArg (fun z : (Subtype A × Subtype A) × Subtype A × Subtype A =>
      ((z.1.1.val,z.1.2.val),(z.2.1.val,z.2.2.val))) he
    dsimp only at he'
    rw [hr _ ha,hr _ hb,hr _ hc,hr _ hd,hr _ ha',hr _ hb',hr _ hc',hr _ hd'] at he'
    exact he'

theorem mixed_count (G J : H → V) (s : H) (E : H × H → Prop)
    (b : ℝ) (hb : 0 < b) (he : b*size H^2 ≤ num E)
    (hs : ∀ i j, E (i,j) → A i ∧ B.near 1 (F i+G j+J (s-i-j))) :
    b^4*size H^3 ≤ num ((B.scaled 4).inQuad A F) := by
  let R := fun z y => E (z-y,y)
  have h : num E ≤ num (fun z : H × H => R z.1 z.2) := by
    apply num_inj (fun p => (p.1+p.2,p.2))
    · intro x hx
      simpa [R] using hx
    · rintro ⟨a,b⟩ ⟨c,d⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨ha,rfl⟩ := h
      rw [add_right_cancel ha]
  have h₁ := four_cycles R b hb (he.trans h)
  have h₂ : num (fun z : (H × H) × H × H =>
        (R z.1.1 z.2.1 ∧ R z.1.2 z.2.1) ∧ (R z.1.1 z.2.2 ∧ R z.1.2 z.2.2)) ≤
      num (fun p : ((H × H) × (H × H)) × H => (B.scaled 4).inQuad A F p.1) := by
    apply num_inj rectMap
    · rintro ⟨⟨a,b⟩,u,v⟩ ⟨⟨ha,hb⟩,hc,hd⟩
      have h1 := hs (a-u) u ha
      have h2 := hs (b-u) u hb
      have h3 := hs (a-v) v hc
      have h4 := hs (b-v) v hd
      refine ⟨h1.1,h2.1,h3.1,h4.1,?_,B.rect_equation F G J s a b u v h1.2 h2.2 h3.2 h4.2⟩
      dsimp only [rectMap]
      abel
    · exact fun _ _ _ _ he => rect_inj he
  have h₃ := h₁.trans h₂
  have ht : num (fun p : ((H × H) × H × H) × H => (B.scaled 4).inQuad A F p.1) =
      num ((B.scaled 4).inQuad A F)*size H := by
    have e := num_prod ((B.scaled 4).inQuad A F) (fun _ : H => True)
    rw [show num (fun _ : H => True) = size H by simp [num,size]] at e
    simpa only [and_true] using e
  rw [ht] at h₃
  apply le_of_mul_le_mul_right _ (size_pos H)
  linarith only [h₃]

end Balls
end Cyclic

end

/-! ## 83. Converting the density and covering hypotheses -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
namespace Balls
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
variable {α : Type}
  [Fintype α]

open Counting
variable [Fintype H]
variable (B : Balls V) (A : H → Prop) (F : H → V) (K : ℝ)

theorem domain_size :
    num (B.inQuad A F) ≤ num A * size H^2 := by
  have e : num (fun z : H × H × H => A z.1) = num A*size H^2 := by
    have he := num_prod A (fun _ : H × H => True)
    rw [show num (fun _ : H × H => True) = size (H × H) by simp [num,size],size_prod] at he
    simpa only [and_true,pow_two] using he
  rw [← e]
  apply num_inj (fun z => (z.1.1,z.1.2,z.2.1))
  · exact fun _ h => h.1
  · rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨a',b'⟩,c',d'⟩ h h' hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl⟩ := hh
    have e₁ : a-b = c-d := h.2.2.2.2.1
    have e₂ : a-b = c-d' := h'.2.2.2.2.1
    rw [sub_right_inj.mp (e₁.symm.trans e₂)]

theorem domain_data (hk : 2 ≤ K) (h : size H^3 / K ≤ num (B.inQuad A F)) :
    Nonempty (Subtype A) ∧ size H/K ≤ num A ∧
    size (Subtype A)^3 / K ≤
      B.quadruples (fun x : Subtype A => x.val) (fun x => F x.val) := by
  have hn := size_pos H
  have hh : size H/K ≤ num A := by
    apply le_of_mul_le_mul_right _ (pow_pos hn 2)
    have ht := h.trans (B.domain_size A F)
    rw [div_mul_eq_mul_div,← pow_succ']
    exact ht
  have hk' : 0 < K := by linarith
  have ha : 0 < num A := (div_pos hn hk').trans_le hh
  unfold num at ha
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter A).card by exact_mod_cast ha)
  have ne : Nonempty (Subtype A) := ⟨⟨i,(mem_filter.mp hi).2⟩⟩
  refine ⟨ne,hh,?_⟩
  apply le_trans _ (h.trans (B.num_erase_subtype A F))
  rw [subsize]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (num_nonneg _) (num_le A) _) hk'.le

theorem cover_energy (hk : 2 ≤ K) (hA : size H/K ≤ num A)
    (φ : Subtype A × Subtype A → α) (hφ : size α ≤ K * size H)
    (h : ∀ x y : Subtype A × Subtype A, φ x = φ y →
      x.1.val - x.2.val = y.1.val - y.2.val ∧
      B.near 2 ((F x.1.val - F x.2.val)-(F y.1.val-F y.2.val))) :
    size H^3 / K^5 ≤ num ((B.scaled 2).inQuad A F) := by
  have hk' : 0 < K := by linarith
  have hn := size_pos H
  have h0 := (div_pos hn hk').trans_le hA
  unfold num at h0
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter A).card by exact_mod_cast h0)
  have : Nonempty (Subtype A) := ⟨⟨i,(mem_filter.mp hi).2⟩⟩
  let P := fun z : (Subtype A × Subtype A) × Subtype A × Subtype A => φ z.1 = φ z.2
  have h₁ : num P ≤ num ((B.scaled 2).inQuad A F) := by
    apply num_inj (fun z => ((z.1.1.val,z.1.2.val),(z.2.1.val,z.2.2.val)))
    · exact fun z hz => ⟨z.1.1.property,z.1.2.property,z.2.1.property,z.2.2.property,h _ _ hz⟩
    · intro z w _ _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext (Subtype.ext e.1.1) (Subtype.ext e.1.2))
        (Prod.ext (Subtype.ext e.2.1) (Subtype.ext e.2.2))
  have hc := collision_values φ
  rw [size_prod,subsize] at hc
  have h₂ : (size H/K)^4 ≤ (K*size H)*num ((B.scaled 2).inQuad A F) := by
    have he := pow_le_pow_left₀ (div_pos hn hk').le hA 4
    rw [show num A^4 = (num A*num A)^2 by ring] at he
    exact (he.trans hc).trans (mul_le_mul hφ h₁ (num_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos hk' hn)
  apply le_trans _ h₂
  exact le_of_eq (by field_simp)

omit [AddCommGroup H] in
theorem final_size {S : Subtype A → Prop} (hk : 2 ≤ K) (ha : size H/K ≤ num A)
    (hs : Real.exp (-(72076*Real.log K))*size (Subtype A) ≤ num S) :
    Real.exp (-(72077*Real.log K))*size H ≤ num S := by
  have hk' : 0 < K := by linarith
  rw [subsize] at hs
  have ht := (mul_le_mul_of_nonneg_left ha (Real.exp_pos (-(72076*Real.log K))).le).trans hs
  have e : size H/K = Real.exp (-Real.log K)*size H := by
    rw [Real.exp_neg,Real.exp_log hk',inv_mul_eq_div]
  rw [e,← mul_assoc,← Real.exp_add] at ht
  exact le_trans (by exact le_of_eq (by congr 2; ring)) ht

end Balls
end Cyclic

end

/-! ## 84. The energy version and the mixed-sum corollary -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
open Balls Counting
set_option autoImplicit false
set_option exponentiation.threshold 8100

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]

variable (B : Balls V) (A : H → Prop) (F : H → V) (K : ℝ)

def symbols := ((univ.filter A).image F).card

omit [AddCommGroup V] [AddCommGroup H] in
theorem alphabet_size :
    (univ.image (fun i : Subtype A => F i.val)).card = symbols A F := by
  unfold symbols
  congr 1
  ext y
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i.val,mem_filter.mpr ⟨mem_univ _,i.property⟩,e⟩
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨i,(mem_filter.mp hi).2⟩,mem_univ _,e⟩

theorem metric_differences (hk : 2 ≤ K) (he : size H^3 / K ≤ num (B.inQuad A F)) :
    ∃ (S : H → Prop) (x₀ : H) (T : Finset V) (Q : ℕ),
      (∀ x, S x → A x) ∧ Real.exp (-(72077*Real.log K))*size H ≤ num S ∧ S x₀ ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + Real.log (symbols A F)))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, ∃ i, S i ∧ F i - F x₀ = z) ∧
      ∀ i, S i → B.spans T (16*Q) (F i - F x₀) := by
  obtain ⟨hne,ha,h⟩ := B.domain_data A F K hk he
  obtain ⟨D,i₀,T,Q,hD,h₀,hQ,hT,ht,hf⟩ :=
    B.graph_plain (fun i : Subtype A => i.val) (fun i => F i.val) Subtype.val_injective K hk h
  obtain ⟨S,hs,hh⟩ := transfer A D
  rw [alphabet_size] at hQ
  refine ⟨S,i₀.val,T,Q,?_,(final_size A K hk ha hD).trans_eq hs.symm, (hh _).mpr ⟨i₀,h₀,rfl⟩,
    hQ,hT,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (hh x).mp hx
    exact i.property
  · intro z hz
    obtain ⟨i,hdi,hf'⟩ := ht z hz
    exact ⟨i.val,(hh _).mpr ⟨i,hdi,rfl⟩,hf'⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := (hh i).mp hi
    exact hf j hj

theorem metric_words (hk : 2 ≤ K) (he : size H^3 / K ≤ num (B.inQuad A F))
    (hd : B.doubles) (s j : ℕ) (hj : 0 < j) :
    ∃ (S : H → Prop) (T : Finset V) (Q : ℕ),
      (∀ x, S x → A x) ∧ Real.exp (-(72077*Real.log K))*size H ≤ num S ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + s+j))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, relation (fun i => i) F S s j z) ∧
      ∀ z, relation (fun i => i) F S s j z → B.spans T (16*Q) z := by
  obtain ⟨hne,ha,h⟩ := B.domain_data A F K hk he
  obtain ⟨D,T,Q,hD,hQ,hT,ht,hf⟩ :=
    B.graph_weighted hd (fun i : Subtype A => i.val) (fun i => F i.val) Subtype.val_injective
      K hk h s j hj
  obtain ⟨S,hs,hh⟩ := transfer A D
  have hw (v : V) :
      relation (fun i : Subtype A => i.val) (fun i => F i.val) D s j v ↔
      relation (fun i => i) F S s j v := by
    rw [relation_iff _ _ _ _ _ (0,v) rfl,relation_iff _ _ _ _ _ (0,v) rfl]
    exact recover_words (xy (fun i : H => i) F) A D S hh _ _ _
  refine ⟨S,T,Q,?_,(final_size A K hk ha hD).trans_eq hs.symm,hQ,hT,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (hh x).mp hx
    exact i.property
  · exact fun z hz => (hw z).mp (ht z hz)
  · exact fun z hz => hf z ((hw z).mpr hz)

theorem metric_mixed (G J : H → V) (s : H) (E : H × H → Prop) (b : ℝ)
    (hb : 0 < b) (he : b*size H^2 ≤ num E)
    (h : ∀ i j, E (i,j) → A i ∧ B.near 1 (F i+G j+J (s-i-j))) :
    let K := max 2 (1/b^4)
    ∃ (S : H → Prop) (x₀ : H) (T : Finset V) (Q : ℕ),
      (∀ x, S x → A x) ∧ Real.exp (-(72077*Real.log K))*size H ≤ num S ∧ S x₀ ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + Real.log (symbols A F)))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, ∃ i, S i ∧ F i - F x₀ = z) ∧
      ∀ i, S i → B.spans T (64*Q) (F i - F x₀) := by
  let k := max 2 (1/b^4)
  have hk : 2 ≤ k := le_max_left _ _
  have hc := mixed_count B A F G J s E b hb he h
  have h₁ : size H^3/k ≤ num ((B.scaled 4).inQuad A F) := by
    apply le_trans (div_le_div_of_nonneg_left (pow_nonneg (size_nonneg H) 3)
      (by positivity : 0 < (1:ℝ)/b^4) (show 1/b^4 ≤ k from le_max_right _ _))
    rw [one_div,div_inv_eq_mul,mul_comm]
    exact hc
  obtain ⟨S,x,T,Q,hS,hc',hx,hQ,hT,ht,hf⟩ := metric_differences (B.scaled 4) A F k hk h₁
  refine ⟨S,x,T,Q,hS,hc',hx,hQ,hT,ht,?_⟩
  intro i hi
  rw [show 64*Q = 4*(16*Q) by ring]
  exact hf i hi

end Cyclic

end

/-! ## 85. The full metric compression statements -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic
open Balls Counting
set_option autoImplicit false
set_option exponentiation.threshold 8100

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable (B : Balls V) (A : H → Prop) (F : H → V) (K : ℝ)

def covered : Prop :=
  size H/K ≤ num A ∧ ∃ m : ℕ, (m:ℝ) ≤ K ∧
    ∀ h : H, ∃ centres : Fin m → V, ∀ i j, A i → A j → i-j=h →
      ∃ t, B.near 1 (F i-F j-centres t)

def compressible := covered B A F K ∨ size H^3/K ≤ num (B.inQuad A F)

theorem from_cover (hk : 2 ≤ K) (h : covered B A F K) :
    size H^3/K^5 ≤ num ((B.scaled 2).inQuad A F) := by
  obtain ⟨ha,m,hm,hc⟩ := h
  choose centres hc using hc
  have he (z : Subtype A × Subtype A) : ∃ t,
      B.near 1 (F z.1.val - F z.2.val - centres (z.1.val-z.2.val) t) :=
    hc _ _ _ z.1.property z.2.property rfl
  choose loc hl using he
  let φ := fun z : Subtype A × Subtype A => (z.1.val-z.2.val,loc z)
  apply B.cover_energy A F K hk ha φ
  · rw [size_prod,show size (Fin m) = m by simp [size],mul_comm]
    exact mul_le_mul_of_nonneg_right hm (size_nonneg H)
  · intro a b hφ
    have h1 : a.1.val - a.2.val = b.1.val-b.2.val := congrArg Prod.fst hφ
    have h2 : loc a = loc b := congrArg Prod.snd hφ
    have he₁ := hl a
    rw [h1,h2] at he₁
    exact ⟨h1,B.join he₁ (B.symm (hl b))⟩

theorem full_energy (hk : 2 ≤ K) (h : compressible B A F K) :
    size H^3/K^5 ≤ num ((B.scaled 2).inQuad A F) := by
  rcases h with hc | he
  · exact from_cover B A F K hk hc
  · have hK : K ≤ K^5 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 1 ≤ 5)
    apply le_trans (div_le_div_of_nonneg_left (pow_nonneg (size_nonneg H) _) (by linarith) hK)
    refine he.trans (num_mono ?_)
    rintro z ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1,h2,h3,h4,h5,B.mono (by decide : 1 ≤ 2*1) h6⟩

theorem metric_compression (hk : 2 ≤ K) (h : compressible B A F K) :
    ∃ (S : H → Prop) (x₀ : H) (T : Finset V) (Q : ℕ),
      (∀ x, S x → A x) ∧ Real.exp (-(360385*Real.log K))*size H ≤ num S ∧ S x₀ ∧
      (Q:ℝ) ≤ (200000*(180*Real.log K + Real.log (symbols A F)))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, ∃ i, S i ∧ F i - F x₀ = z) ∧
      ∀ i, S i → B.spans T (32*Q) (F i - F x₀) := by
  have hK : 2 ≤ K^5 := hk.trans
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 1 ≤ 5))
  obtain ⟨S,x,T,Q,hS,hc,hx,hQ,hT,ht,hf⟩ :=
    metric_differences (B.scaled 2) A F _ hK (full_energy B A F K hk h)
  rw [Real.log_pow,show 72077*((5:ℕ)*Real.log K) = 360385*Real.log K by push_cast; ring] at hc
  rw [Real.log_pow,show 36*((5:ℕ)*Real.log K) = 180*Real.log K by push_cast; ring] at hQ
  refine ⟨S,x,T,Q,hS,hc,hx,hQ,hT,ht,?_⟩
  intro i hi
  rw [show 32*Q=2*(16*Q) by ring]
  exact hf i hi

theorem weighted_compression (hk : 2 ≤ K) (h : compressible B A F K)
    (hd : B.doubles) (s j : ℕ) (hj : 0 < j) :
    ∃ (S : H → Prop) (T : Finset V) (Q : ℕ),
      (∀ x, S x → A x) ∧ Real.exp (-(360385*Real.log K))*size H ≤ num S ∧
      (Q:ℝ) ≤ (200000*(180*Real.log K + s+j))^8000 ∧ T.card ≤ Q ∧
      (∀ z ∈ T, relation (fun i => i) F S s j z) ∧
      ∀ z, relation (fun i => i) F S s j z → B.spans T (32*Q) z := by
  have hK : 2 ≤ K^5 := hk.trans
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 1 ≤ 5))
  obtain ⟨S,T,Q,hS,hc,hQ,hT,ht,hf⟩ :=
    metric_words (B.scaled 2) A F _ hK (full_energy B A F K hk h) (B.scaled_doubles 2 hd) s j hj
  rw [Real.log_pow,show 72077*((5:ℕ)*Real.log K) = 360385*Real.log K by push_cast; ring] at hc
  rw [Real.log_pow,show 36*((5:ℕ)*Real.log K) = 180*Real.log K by push_cast; ring] at hQ
  refine ⟨S,T,Q,hS,hc,hQ,hT,ht,?_⟩
  intro z hz
  rw [show 32*Q=2*(16*Q) by ring]
  exact hf z hz

end Cyclic

end

#print axioms Cyclic.noisy_cover

#print axioms Cyclic.Records.shared_additive

#print axioms Cyclic.rational_intersection

#print axioms Cyclic.metric_compression

#print axioms Cyclic.weighted_compression

#print axioms Cyclic.metric_mixed
