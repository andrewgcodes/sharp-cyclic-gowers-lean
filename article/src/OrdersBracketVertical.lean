import OrdersBracketLine
import OrdersBracketNormalize

/-! Vertical periods on the cover of exponent a*(s+G.step).
Every integer direction is allowed, so radial interpolation suffices
both for the individual coordinates and the translated monomial. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

variable {G : Model d} {g : (Fin b → ℤ) → Vec d} {l : (Fin b → ℤ) → ℝ}

lemma int_pow_smul {X : Type} [AddCommGroup X] (p a : ℕ) (n : X) :
    (p:ℤ)^a • n = (p^a : ℕ) • n := by
  rw [← Nat.cast_pow,natCast_zsmul]

theorem radial [Fact (Nat.Prime p)] (hp : k < p)
    (hg : ∀ n, curveGrading.deg k (fun t : ℤ => l (t • n)))
    (hi : ∀ n, ∃ z : ℤ, l ((p^a : ℕ) • n) = z)
    (x : Fin b → ℤ) : ∃ z : ℤ, (p:ℝ)^(a*k) * l x = z := by
  have h := cleared_line (a := a) hp (hg x) (by
    intro j
    rw [mul_smul,int_pow_smul]
    exact hi _) 1
  simpa using h

theorem coordinate [Fact (Nat.Prime p)] (hp : G.step < p)
    (hg : ∀ n, G.Curve (fun t : ℤ => g (t • n)))
    (hgi : ∀ n, integral (g ((p^a : ℕ) • n)))
    (x : Fin b → ℤ) (i : Fin d) :
    ∃ z : ℤ, (p:ℝ)^(a*G.w i) * g x i = z :=
  radial (a := a) (l := fun n => g n i) ((G.degree i).trans_lt hp)
    (fun n => hg n i) (fun n => hgi n i) x

lemma mon_integral (Q : Fin d → ℕ) {x : Vec d} (hx : integral x) :
    ∃ z : ℤ, Bin.mon Q x = z := by
  choose a ha using hx
  choose c hc using fun i => Period.bin_int (Q i) (a i)
  exact ⟨∏ i, c i,by simp only [Bin.mon,ha,hc,Int.cast_prod]⟩

theorem translated [Fact (Nat.Prime p)] (hp : G.step < p)
    (hg : ∀ n, G.Curve (fun t : ℤ => g (t • n)))
    (hgi : ∀ n, integral (g ((p^a : ℕ) • n)))
    (x : Fin b → ℤ) (Q : Bin.Index G) {z : Vec d} (hz : integral z) :
    ∃ j : ℤ, (p:ℝ)^(a*G.step) * Bin.mon Q.val (G.mul z (G.inv (g x))) = j := by
  apply radial (l := fun n => Bin.mon Q.val (G.mul z (G.inv (g n)))) hp
  · intro n
    exact Multi.sub_form curveGrading (G := G)
      (p := fun t : ℤ => G.mul z (G.inv (g (t • n))))
      ((G.curve_const z).mul (hg n).inv)
      ((Bin.Form.monomial G Q.val).mono Q.property)
  · intro n
    exact mon_integral _ (G.mul_integral hz (G.inv_integral (hgi n)))

theorem scalar_increment [Fact (Nat.Prime p)] (hs : s < p)
    (hl : ∀ x n, curveGrading.deg s (fun t : ℤ => l (x + t • n)))
    (hli : ∀ n, ∃ z : ℤ, l ((p^a : ℕ) • n) = z)
    (e : ℕ) (n m : Fin b → ℤ) :
    ∃ j : ℤ, l (n + (p^(a*(s+e)) : ℕ) • m) - l n = (p:ℝ)^(a*e)*j := by
  have hdeg : ∀ n, curveGrading.deg s (fun t : ℤ => l (t • n)) := by
    intro x
    simpa using hl 0 x
  obtain ⟨j,hj⟩ := increment hs (curveGrading.scale ((p:ℝ)^(a*s)) (hl n m))
    (fun t => radial hs hdeg hli (n + t • m)) (a*(s+e))
  refine ⟨j,?_⟩
  simp only [int_pow_smul,zero_smul,add_zero] at hj
  have hn : (p:ℝ)^(a*s) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  apply mul_left_cancel₀ hn
  rw [mul_sub,hj, Nat.mul_add a s e,pow_add,mul_assoc]

theorem period [Fact (Nat.Prime p)] (hp : G.step < p) (hs : s < p)
    (hg : ∀ n, G.Curve (fun t : ℤ => g (t • n)))
    (hgi : ∀ n, integral (g ((p^a : ℕ) • n)))
    (hl : ∀ x n, curveGrading.deg s (fun t : ℤ => l (x + t • n)))
    (hli : ∀ n, ∃ z : ℤ, l ((p^a : ℕ) • n) = z)
    (n m : Fin b → ℤ) (Q : Bin.Index G) {z : Vec d} (hz : integral z) :
    ∃ j : ℤ, (l (n + (p^(a*(s+G.step)) : ℕ) • m) - l n) *
      Bin.mon Q.val (G.mul z (G.inv (g n))) = j := by
  obtain ⟨v,hv⟩ := translated hp hg hgi n Q hz
  obtain ⟨u,hu⟩ := scalar_increment hs hl hli G.step n m
  exact ⟨u*v,by rw [hu,Int.cast_mul,← hv]; ring⟩

lemma vec_congruent {N : ℕ} (x y : Fin b → ℤ)
    (h : ∀ i, (x i : ZMod N) = y i) : ∃ m, y = x + N • (m : Fin b → ℤ) := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) N).mp (h i)
  refine ⟨m,funext fun i => ?_⟩
  rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,← hm]
  abel

theorem period_of_eq [Fact (Nat.Prime p)] (hp : G.step < p) (hs : s < p)
    (hg : ∀ n, G.Curve (fun t : ℤ => g (t • n)))
    (hgi : ∀ n, integral (g ((p^a : ℕ) • n)))
    (hl : ∀ x n, curveGrading.deg s (fun t : ℤ => l (x + t • n)))
    (hli : ∀ n, ∃ z : ℤ, l ((p^a : ℕ) • n) = z)
    (x y : Fin b → ℤ) (hxy : ∀ i, (x i : ZMod (p^(a*(s+G.step)))) = y i)
    (Q : Bin.Index G) (z : Vec d) (hz : integral z) :
    ∃ j : ℤ, (l y - l x) * Bin.mon Q.val (G.mul z (G.inv (g x))) = j := by
  obtain ⟨m,rfl⟩ := vec_congruent x y hxy
  exact period hp hs hg hgi hl hli x m Q hz

#print axioms radial
#print axioms coordinate
#print axioms translated
#print axioms scalar_increment
#print axioms period
#print axioms period_of_eq
end Cyclic.Orders.Agreement.Vertical
end
