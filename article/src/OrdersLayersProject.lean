import OrdersLayersMoves
import OrdersNetworkUses

/-! The alphabet and the output lists lie in the vertical summand.
One extra defining move turns the global estimate into a cancelling
formal sum to which sparse filling applies. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Moves
open Finset Coefficients Denom.Exact
open scoped Classical
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {k d t L D : ℕ}

omit [AddCommGroup H] in
lemma vertical_source [Fintype H] {A : Finset V} {x : Space H V}
    (h : Uses t (A.image vertical) x) : x.1 = 0 ∧ Uses t A x.2 := by
  obtain ⟨m,hm,P,hP,r,z,hr,hr',hz,he⟩ := h
  have hp (i) : (P i).1 = 0 ∧ (P i).2 ∈ A := by
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (hP i)
    rw [← hv']
    exact ⟨rfl,hv⟩
  have hx := congrArg Prod.fst he
  simp only [ev,Prod.smul_fst,Prod.fst_sum,fun i => (hp i).1,smul_zero,sum_const_zero] at hx
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hx
  refine ⟨(smul_eq_zero.mp hx).resolve_left (by positivity),
    m,hm,(fun i => (P i).2),fun i => (hp i).2,r,z,hr,hr',hz,?_⟩
  simpa only [ev,Prod.smul_snd,Prod.snd_sum] using congrArg Prod.snd he

omit [AddCommGroup H] in
lemma project_box {U : Fin d → Space H V} {x : Space H V} (h : IBox t U x)
    (hu : ∀ i, (U i).1 = 0) : x.1 = 0 ∧ IBox t (fun i => (U i).2) x.2 := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨by simp [ev,Prod.fst_sum,hu],z,hz,by simp [ev,Prod.snd_sum]⟩

variable [Module ℚ V] {B : Balls V} {R : Params k H → V}

theorem project_cube (hB : Short.Lift.Stable B) (hf : Fills B (t+1) L R)
    {T : H → Space H V} {U : Fin d → Space H V}
    (hT : ∀ x, (T x).1 = 0) (hU : ∀ i, (U i).1 = 0)
    (c : Params k H) (hh : Thick (lifted B hB D R) (t*1) (IBox t U)
      (alt (fun w => basis (slot w c) - T (slot w c)))) :
    Thick B ((t+1)*D+L) (IBox t (fun i => (U i).2))
      (R c - alt (fun w => (T (slot w c)).2)) := by
  obtain ⟨z,hz,he⟩ := hh
  obtain ⟨hz0,hz'⟩ := project_box hz hU
  refine ⟨z.2,hz',?_⟩
  rw [mul_one] at he
  have hd := (lifted B hB D R).minus he (move B hB D R c)
  have hp := project (B := B) (D := D) (R := R) hd (by
    simp [alt,Prod.fst_sum,hT,hz0,basis,vertical]) hf
  simp only [alt,Prod.snd_sub,Prod.snd_sum,Prod.smul_snd,basis,vertical,
    zero_sub,smul_neg,smul_zero,sum_neg_distrib,sum_const_zero] at hp
  convert hp using 1
  unfold alt
  abel

omit [AddCommGroup H] [AddCommGroup V] [Module ℚ V] in
lemma output_card [Fintype H] {E : Type} (T : H → E) (f : E → V) :
    (Cube.values (fun x => f (T x))).card ≤ (Cube.values T).card := by
  have hval : Cube.values (fun x => f (T x)) = (Cube.values T).image f := by
    rw [Cube.values,Cube.values,image_image]
    rfl
  rw [hval]
  exact card_image_le

theorem project_output [Fintype H] (hB : Short.Lift.Stable B)
    (hf : Fills B (t+1) L R)
    {T : H → Space H V} {U : Fin d → Space H V} (hd : d ≤ t)
    (ht : (Cube.values T).card ≤ 2^t)
    (hU : ∀ i, Uses t ((Cube.values R).image vertical) (U i))
    (hT : ∀ x, Uses t ((Cube.values R).image vertical) (T x))
    (he : ∀ c : Params k H, Thick (lifted B hB D R) (t*1) (IBox t U)
      (alt (fun w => basis (slot w c) - T (slot w c)))) :
    ∃ (T' : H → V) (d' : ℕ) (U' : Fin d' → V), d' ≤ t ∧
      (Cube.values T').card ≤ 2^t ∧ (∀ i, Uses t (Cube.values R) (U' i)) ∧
      (∀ x, Uses t (Cube.values R) (T' x)) ∧
      ∀ c, Thick B ((t+1)*D+L) (IBox t U') (R c - alt (fun w => T' (slot w c))) := by
  have pu (i) := vertical_source (H := H) (V := V) (A := Cube.values R)
    (x := U i) (t := t) (hU i)
  have pt (x) := vertical_source (H := H) (V := V) (A := Cube.values R)
    (x := T x) (t := t) (hT x)
  refine ⟨fun x => (T x).2,d,fun i => (U i).2,hd,?_,fun i => (pu i).2,
    fun x => (pt x).2,fun c => project_cube (T := T) (U := U) hB hf
      (fun x => (pt x).1) (fun i => (pu i).1) c (he c)⟩
  exact (output_card T Prod.snd).trans ht

#print axioms vertical_source
#print axioms project_cube
#print axioms project_output
end Cyclic.Orders.Agreement.Moves
end
