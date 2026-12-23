import OrdersNoiseFoldWidth

/-! Subtract the integer parts of the large
coefficient sum and add an independent bounded integer vector.
The cost of the resulting error is independent of the first
coefficient radius. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
open Cyclic.Orders.NearFour.Exact.Fresh (Digit Raw intVec intVec_bound intVec_inj intVec_surj card_raw ev_add)
variable {d e r R h t : ℕ}
open NearFour (Vec)
variable {P : Fin d → G} {U : Fin d → Vec e} {W : Fin e → G}

section
def carry (U : Fin d → Vec e) (a : Fin d → ℤ) (i : Fin e) := ⌊ev U a i⌋

def draw (P : Fin d → G) (U : Fin d → Vec e) (W : Fin e → G) (a : Code d e T R) :=
  ev P (intVec a.1) + ev W (intVec a.2 - carry U (intVec a.1))

def law (P : Fin d → G) (U : Fin d → Vec e) (W : Fin e → G) (T R : ℕ) :=
  (Law.unif (Code d e T R)).map (draw P U W)

lemma delta (a z : Fin d → ℤ) (h : ∀ i, |ev U z i| ≤ t) (i : Fin e) :
    (carry U (a+z) i - carry U a i).natAbs ≤ t := by
  have h₁ := Int.floor_le (ev U a i)
  have h₂ := Int.lt_floor_add_one (ev U a i)
  have h₃ := Int.floor_le (ev U (a+z) i)
  have h₄ := Int.lt_floor_add_one (ev U (a+z) i)
  rw [ev_add,Pi.add_apply] at h₃ h₄
  have h₅ := abs_le.mp (h i)
  have lo : (⌊ev U a i⌋ : ℝ) - t - 1 < ⌊ev U (a+z) i⌋ := by rw [ev_add,Pi.add_apply];linarith
  have hi : (⌊ev U (a+z) i⌋ : ℝ) < ⌊ev U a i⌋ + (t:ℝ) + 1 := by rw [ev_add,Pi.add_apply];linarith
  norm_cast at lo hi
  unfold carry
  omega

#print axioms delta
end

/-! The enlarged code records a shift of the first
word and the induced carries of the second. For each fixed
shift the original coefficients are recovered in that order. -/
section
omit [Fintype G] in
theorem update (P : Fin d → G) (W : Fin e → G) (T R : ℕ)
    {z : Fin d → ℤ} (hz : ∀ i, (z i).natAbs ≤ h) (hu : ∀ i, |ev U z i| ≤ t) :
    ∃ f : Code d e T R → Code d e (T+h) (R+t), Function.Injective f ∧
      ∀ a, draw P U W (f a) = draw P U W a + ev P z := by
  let gap (a : Raw d T) := carry U (intVec a + z) - carry U (intVec a)
  choose g hg using fun a : Raw d T =>
    intVec_surj (intVec a + z) (R:=T+h) (fun i => (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (intVec_bound a i) (hz i)))
  choose f hf using fun (a : Raw d T) (b : Raw e R) =>
    intVec_surj (intVec b + gap a) (R:=R+t) (fun i => (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (intVec_bound b i) (delta (intVec a) z hu i)))
  refine ⟨fun a => (g a.1,f a.1 a.2),?_,?_⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have h₃ := congrArg intVec h₁
    rw [hg,hg] at h₃
    have h₄ : a = x := intVec_inj (add_right_cancel h₃)
    subst x
    have h₅ := congrArg intVec h₂
    rw [hf,hf] at h₅
    exact Prod.ext rfl (intVec_inj (add_right_cancel h₅))
  rintro ⟨a,b⟩
  simp only [draw,hg,hf,gap]
  rw [show intVec b + (carry U (intVec a + z) - carry U (intVec a)) -
      carry U (intVec a + z) = intVec b - carry U (intVec a) by abel,ev_add]
  abel

#print axioms update
end

/-! Smooth every shift on the finite list with both a coefficient bound and a joint displacement bound. -/
section
def reachable (P : Fin d → G) (U : Fin d → Vec e) (s : ℕ) (r : ℕ) (x : G) :=
  ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ r) ∧ (∀ i, |ev U z i| ≤ ↑(r*s)) ∧ x = ev P z

omit [Fintype G] in
lemma reachable_add (P : Fin d → G) (U : Fin d → Vec e) (s : ℕ) :
    Mask.Additive (reachable P U s) := by
  refine ⟨fun _ => ⟨0,by simp,by intro i;simp [ev];positivity,by simp [ev]⟩,?_,?_⟩
  · rintro r t h x ⟨z,hz,hv,he⟩
    exact ⟨z,fun i => (hz i).trans h,fun i => (hv i).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right s h)),he⟩
  rintro r t x y ⟨z,hz,hv,rfl⟩ ⟨w,hw,hu,rfl⟩
  refine ⟨z+w,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz i) (hw i)),?_,
    (ev_add ..).symm⟩
  intro i
  rw [ev_add,Pi.add_apply,add_mul,Nat.cast_add]
  exact (abs_add_le ..).trans (add_le_add (hv i) (hu i))

lemma hidden (P : Fin d → G) (U : Fin d → Vec e) (W : Fin e → G) (T R h s : ℕ) :
    cap (law P U W T R) (reachable P U s h) ≤
      (d:ℝ)*(2*h)/(2*T+1) + e*(2*((h*s:ℕ):ℝ))/(2*R+1) := by
  refine cap_le (by positivity) ?_
  intro X hX
  have sel (x) : ∃ f : Code d e T R → Code d e (T+h) (R+h*s), Function.Injective f ∧
      (0 < X.mass x → ∀ a, draw P U W (f a) = draw P U W a+x) := by
    by_cases hx : 0 < X.mass x
    · obtain ⟨z,hz,hu,he⟩ := hX x hx
      obtain ⟨f,hf,hh⟩ := update P W T R hz hu
      exact ⟨f,hf,fun _ a => he.symm ▸ hh a⟩
    obtain ⟨f,hf,_⟩ := update P W T R (z:=0) (h:=h) (t:=h*s) (U:=U)
      (by simp) (by intro i;simp [ev];positivity)
    exact ⟨f,hf,fun ht => (hx ht).elim⟩
  choose f hf hh using sel
  exact (channel (draw P U W) (draw P U W) f hf hh).trans (code_price ..)

#print axioms reachable_add
#print axioms hidden
end

end Cyclic.Orders.Joint.Smoothed
end
