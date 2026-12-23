import OrdersDropNearFourDefs
import OrdersDropCompare
import OrdersOrderedMass

/-! Sample the replicas at a fixed total. We first transfer the estimate
on independent admissible labels to the full uniform product. The base
triple is an additional independent draw. Only after this step are
the zero-sum shifts frozen. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Finset Counting Ordered Denom.Exact
open Drop (Trio total move assemble)
open Cube (pr pr_mono pr_partial)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

variable {X H : Type} [Fintype X] [Nonempty X] [AddCommGroup H] [Fintype H]
  {m n l b d e : ℕ}

lemma sample_size (m : ℕ) (X : Type) [Fintype X] :
    size (Fin m → X) = size X^m := by
  simp [size]

lemma sample_transfer (P : X → Prop) [Nonempty {x // P x}]
    (Q : (Fin m → X) → Prop)
    (h : (9:ℝ)/10 ≤ pr (fun v : Fin m → {x // P x} => Q (fun i => v i))) :
    eps 1 * pr P ^ m ≤ pr Q := by
  have hi : num (fun v : Fin m → {x // P x} => Q (fun i => v i)) ≤ num Q := by
    refine num_inj (P := fun v : Fin m → {x // P x} => Q (fun i => v i))
      (Q := Q) (fun v i => (v i).val) (fun _ h => h) ?_
    exact fun v w _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have hs : size {x // P x} = num P := by
    rw [size,Fintype.card_subtype,num]
  rw [Cube.le_pr,sample_size,hs] at h
  rw [Cube.pr_num,div_pow,← mul_div_assoc,Cube.pr_num,sample_size]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by norm_num [eps] : eps 1 ≤ (9:ℝ)/10)
      (pow_nonneg (num_nonneg P) _)).trans (h.trans hi)) (pow_nonneg (size_nonneg _) _)

def Pass (l n : ℕ) (P : X → Fin d → ℝ) (W : Fin e → ℝ)
    {j : ℕ} (U : Fin j → ℝ) (s : Fin m → X) :=
  ∀ v, (∀ i, ∃ x y, IBox l (P (s i)) x ∧ IBox l W y ∧ v = x+y) → IBox n U v

def Family (m l n d e D : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (P : I → Fin d → ℝ) (W : Fin e → ℝ),
    ∃ (j : ℕ) (U : Fin j → ℝ), j ≤ D ∧
      9/10 ≤ pr (fun s : Fin m → I => Pass l n P W U s)

lemma capacities {D : ℕ} (hm : 0 < m) (h : Family m l n d e D) (Q : X → Prop)
    (P : X → Fin d → ℝ) (W : Fin e → ℝ) :
    ∃ (j : ℕ) (U : Fin j → ℝ), j ≤ D ∧
      (eps 1 * pr Q ^ m ≤ pr (fun s : Fin m → X =>
        (∀ i, Q (s i)) ∧ Pass l n P W U s)) := by
  by_cases hx : ∃ x, Q x
  · let : Nonempty {x // Q x} := ⟨⟨_,hx.choose_spec⟩⟩
    obtain ⟨j,U,hj,hh⟩ := h (fun i : {x // Q x} => P i.val) W
    refine ⟨j,U,hj,sample_transfer Q _ ?_⟩
    exact hh.trans (pr_mono fun s hs => ⟨fun i => (s i).property,hs⟩)
  · push Not at hx
    refine ⟨0,0,Nat.zero_le _,?_⟩
    have hz : pr Q = 0 := by simp [Cube.pr_num,num,hx]
    rw [hz,zero_pow hm.ne',mul_zero]
    exact (Cube.pr_range _).1

lemma freeze_shifts {D a : ℕ} (hm : 0 < m) (h : Family m l n d e D) (ha : 1 ≤ a)
    (Q : Trio H → Prop) (hq : eps a ≤ pr Q)
    (P : Trio H → Fin d → ℝ) (W : Fin e → ℝ) :
    ∃ (j : H → ℕ) (U : ∀ x, Fin (j x) → ℝ) (s : Fin m → H × H) (E : Trio H → Prop),
      (∀ x, j x ≤ D) ∧ eps ((2*m+3)*a) ≤ pr E ∧
      ∀ y, E y → Q y ∧ (∀ i, Q (move y (s i))) ∧
        Pass l n P W (U (total y)) (fun i => move y (s i)) := by
  let q := fun v z => Q (assemble v z)
  choose j U hj hu using fun v => capacities hm h (q v) (fun z => P (assemble v z)) W
  let good := fun y (s : Fin m → H × H) => Q y ∧ (∀ i, Q (move y (s i))) ∧
    Pass l n P W (U (total y)) (fun i => move y (s i))
  have hp : eps a ≤ pr (fun y : H × H × H => q y.1 y.2) :=
    hq.trans_eq (Cube.pr_equiv Drop.coordinates Q).symm
  let rich := fun y : Trio H => Q y ∧ eps (a+1) ≤ pr (q (total y))
  have hrich : eps (a+1) ≤ pr rich := by
    rw [← Cube.pr_equiv (Drop.coordinates (H := H)) rich,Drop.ehalf]
    have he (y : Trio H) : total (Drop.coordinates y) = y.1 :=
      congrArg Prod.fst (Drop.coordinates.symm_apply_apply y)
    simp only [rich,he,Drop.ehalf]
    exact Drop.pruneExp q (Drop.epos _).le hp
  have hgood (y) (hy : rich y) :
      eps (1+(a+1)*m) ≤ pr (good y) := by
    rw [Drop.eadd,Drop.emul]
    let g : Equiv.Perm (Fin m → H × H) := Equiv.addLeft (fun _ => (y.1,y.2.1))
    have hh := hu (total y)
    rw [← Cube.pr_equiv g] at hh
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Drop.epos _).le hy.2 m)
      (Drop.epos _).le).trans (hh.trans (pr_mono ?_))
    intro s hs
    have hmove (i) : assemble (total y) (g s i) = move y (s i) := Drop.move_coord y _
    refine ⟨hy.1,fun i => ?_,?_⟩
    · rw [← hmove]
      exact hs.1 i
    · intro v hv
      apply hs.2 v
      intro i
      change ∃ x z, IBox l (P (assemble (total y) (g s i))) x ∧ IBox l W z ∧ v = x+z
      rw [hmove]
      exact hv i
  have hall := (mul_le_mul_of_nonneg_right hrich (Drop.epos _).le).trans
    (pr_partial rich good hgood)
  rw [← Drop.eadd,← pr_bij (Equiv.prodComm (Fin m → H × H) (Trio H))] at hall
  obtain ⟨s,hs⟩ := choose_fibre hall
  refine ⟨j,U,s,fun y => good y s,hj,(Drop.emono ?_).trans hs,fun _ h => h⟩
  have hm' : (a+1)*m ≤ 2*a*m := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul  _ 3 a, mul_assoc 2 m a, mul_comm m a]
  rw [mul_assoc] at hm'
  omega

#print axioms freeze_shifts
end Cyclic.Orders.NearFour.Three
end
