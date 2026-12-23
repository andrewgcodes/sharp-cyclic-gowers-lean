import OrdersPeel
import OrdersFibreExactFourDefs
import GowersOrthogonality

/-! A one-coordinate cutoff loses at most its threshold in the joint law.
Iterating this for a finite set of coordinates retains every previously
proved test, even if the choices inside the next fibre depend on that test. -/
noncomputable section
namespace Cyclic.Orders.Flag.Grid
open Finset Function
open Sharp (eps)
open NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Cube (pr pr_mono)
variable {p r n : ℕ} [NeZero p] {E : (Fin r → ZMod p) → Prop}

def mass (E : (Fin r → ZMod p) → Prop) (i : Fin r) (h : Fin r → ZMod p) :=
  pr (fun x => E (update h i x))

lemma mass_mean (E : (Fin r → ZMod p) → Prop) (i : Fin r) : (𝔼 h, mass E i h) = pr E := by
  let f := fun v : (Fin r → ZMod p) × ZMod p => (update v.1 i v.2, v.1 i)
  have hf : Involutive f := by
    rintro ⟨h,x⟩
    simp [f]
  have he := Fintype.expect_equiv (hf.toPerm)
    (fun v => if E (update v.1 i v.2) then (1:ℝ) else 0)
    (fun v => if E v.1 then (1:ℝ) else 0) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at he
  simp only [mass,Gowers.pr_expect]
  apply he.trans
  exact expect_congr rfl fun h _ => Fintype.expect_const (ι:=ZMod p) (if E h then (1:ℝ) else 0)

lemma loss (E : (Fin r → ZMod p) → Prop) (i : Fin r) (k : ℕ) :
    pr E ≤ pr (fun h => E h ∧ eps k ≤ mass E i h) + eps k := by
  let F := fun h => E h ∧ eps k ≤ mass E i h
  have he (h : Fin r → ZMod p) : mass E i h ≤ mass F i h + eps k := by
    by_cases hh : eps k ≤ mass E i h
    · apply le_add_of_le_of_nonneg _ (eps_pos _).le
      apply pr_mono
      intro x hx
      exact ⟨hx, by simpa only [mass,update_idem] using hh⟩
    · exact (not_le.mp hh).le.trans (le_add_of_nonneg_left (Cube.pr_range _).1)
  have hb := expect_le_expect (s:=univ) (fun h _ => he h)
  rwa [expect_add_distrib,mass_mean,mass_mean,Fintype.expect_const] at hb

lemma budget (n r : ℕ) : (r:ℝ) * eps (n+r+2) ≤ eps n - eps (n+1) := by
  have hr : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  apply (mul_le_mul_of_nonneg_right hr (eps_pos _).le).trans
  simp only [eps,pow_add]
  field_simp
  norm_num

theorem iterate (P : Finset (Fin r) → (Fin r → ZMod p) → Prop)
    (he : eps n ≤ pr E) (hbase : ∀ h, E h → P ∅ h)
    (step : ∀ (S : Finset (Fin r)) (j : Fin r), j ∉ S → ∀ h, P S h →
      eps (n+r+2) ≤ mass (P S) j h → P (insert j S) h) :
    ∃ F, (∀ h, F h → E h) ∧ eps (n+1) ≤ pr F ∧ ∀ h, F h → P univ h := by
  have aux (S : Finset (Fin r)) :
      ∃ F, (∀ h, F h → E h) ∧ eps n - (S.card:ℝ)*eps (n+r+2) ≤ pr F ∧
        ∀ h, F h → P S h := by
    induction S using Finset.induction_on with
    | empty => exact ⟨E,fun _ h => h,by simpa using he,hbase⟩
    | @insert j S hj ih =>
      obtain ⟨F,hF,hden,hP⟩ := ih
      refine ⟨fun h => F h ∧ eps (n+r+2) ≤ mass F j h,fun h hh => hF h hh.1,?_,?_⟩
      · rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
        linarith only [hden,loss F j (n+r+2)]
      · intro h hh
        exact step S j hj h (hP h hh.1) (hh.2.trans (pr_mono fun x hx => hP _ hx))
  obtain ⟨F,hF,hden,hP⟩ := aux univ
  rw [card_univ,Fintype.card_fin] at hden
  exact ⟨F,hF,by linarith only [hden,budget n r],hP⟩

theorem trim (he : eps n ≤ pr E) :
    ∃ F, (∀ h, F h → E h) ∧ eps (n+1) ≤ pr F ∧ ∀ h, F h → ∀ i : Fin r,
      eps (n+r+2) ≤ pr (fun x => E (update h i x)) := by
  let P := fun (S : Finset (Fin r)) h => E h ∧ ∀ j ∈ S, eps (n+r+2) ≤ mass E j h
  have step (S : Finset (Fin r)) (j : Fin r) (_ : j ∉ S) (h) (hh : P S h)
      (hp : eps (n+r+2) ≤ mass (P S) j h) : P (insert j S) h := by
    refine ⟨hh.1,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact hp.trans (pr_mono fun _ hx => hx.1)
    · exact hh.2 i hi
  obtain ⟨F,hF,hden,hP⟩ := iterate P he (fun h hh => ⟨hh,by simp⟩) step
  exact ⟨F,hF,hden,fun h hh i => (hP h hh).2 i (mem_univ i)⟩

#check trim
#print axioms trim
end Cyclic.Orders.Flag.Grid
end
