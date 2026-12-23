import OrdersScaledTestInitial

/-! At each total the multiplier is chosen before the
zero-sum shifts. All replicas of a given total therefore use
the same multiplier. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx pr_bij)
open NearFour (Vec Formal)
open NearFour.Metric (Close)
open Cube (pr pr_mono pr_partial)
open Sharp (eps)
open Drop (Trio move total assemble)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I X : Type} [AddCommGroup G] [Fintype I] [AddCommGroup I] [Fintype X] [Nonempty X]
    {m n j k d e r l b A C t s a : ℕ}
    {π : Vec r →+ G} {W : Fin e → G}

open Ordered Counting

theorem freeze_shifts {D a : ℕ} (hm : 0 < m) (h : Family π m l b n d e D) (ha : 1 ≤ a)
    (Q : Trio I → Prop) (hq : eps a ≤ pr Q)
    (P : Trio I → Fin d → G) (W : Fin e → G) :
    ∃ (j : I → ℕ) (U : ∀ x, Fin (j x) → G) (L : I → ℕ) (s : Fin m → I × I) (E : Trio I → Prop),
      (∀ x, j x ≤ D) ∧ (∀ x, 1 ≤ L x) ∧ (∀ x, L x ≤ 2^n) ∧ eps ((2*m+3)*a) ≤ pr E ∧
      ∀ y, E y → Q y ∧ (∀ i, Q (move y (s i))) ∧
        Pass π l b P W (U (Drop.total y)) (L (Drop.total y)) (fun i => move y (s i)) := by
  let q := fun v z => Q (assemble v z)
  choose j U L hj hL hL' hu using fun v => capacities hm h (q v) (fun z => P (assemble v z)) W
  let good := fun y (s : Fin m → I × I) => Q y ∧ (∀ i, Q (move y (s i))) ∧
    Pass π l b P W (U (Drop.total y)) (L (Drop.total y)) (fun i => move y (s i))
  have hp : eps a ≤ pr (fun y : I × I × I => q y.1 y.2) :=
    hq.trans_eq (Cube.pr_equiv Drop.coordinates Q).symm
  let rich := fun y : Trio I => Q y ∧ eps (a+1) ≤ pr (q (Drop.total y))
  have hrich : eps (a+1) ≤ pr rich := by
    rw [← Cube.pr_equiv (Drop.coordinates (H := I)) rich,Drop.ehalf]
    have he (y : Trio I) : Drop.total (Drop.coordinates y) = y.1 :=
      congrArg Prod.fst (Drop.coordinates.symm_apply_apply y)
    simp only [rich,he,Drop.ehalf]
    exact Drop.pruneExp q (Drop.epos _).le hp
  have hgood (y) (hy : rich y) :
      eps (1+(a+1)*m) ≤ pr (good y) := by
    rw [Drop.eadd,Drop.emul]
    let g : Equiv.Perm (Fin m → I × I) := Equiv.addLeft (fun _ => (y.1,y.2.1))
    have hh := hu (Drop.total y)
    rw [← Cube.pr_equiv g] at hh
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Drop.epos _).le hy.2 m)
      (Drop.epos _).le).trans (hh.trans (pr_mono ?_))
    intro s hs
    have hmove (i) : assemble (Drop.total y) (g s i) = move y (s i) := Drop.move_coord y _
    refine ⟨hy.1,fun i => ?_,?_⟩
    · rw [← hmove]
      exact hs.1 i
    · intro v hv
      apply hs.2 v
      intro i
      change ∃ x z, IBox l (P (assemble (Drop.total y) (g s i))) x ∧ IBox l W z ∧ Close π (2^l) (v-(x+z))
      rw [hmove]
      exact hv i
  have hall := (mul_le_mul_of_nonneg_right hrich (Drop.epos _).le).trans
    (pr_partial rich good hgood)
  rw [← Drop.eadd,← pr_bij (Equiv.prodComm (Fin m → I × I) (Trio I))] at hall
  obtain ⟨s,hs⟩ := choose_fibre hall
  refine ⟨j,U,L,s,fun y => good y s,hj,hL,hL',(Drop.emono ?_).trans hs,fun _ h => h⟩
  have hm' : (a+1)*m ≤ 2*a*m := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul  _ 3 a, mul_assoc 2 m a, mul_comm m a]
  rw [mul_assoc] at hm'
  omega

#print axioms freeze_shifts

end Cyclic.Orders.Joint.ScaledPair
end
