import OrdersApexExactFourCount
import OrdersApexExactFourDigits
import OrdersDenomExactFourDefs

/-! For each chosen test, put the common multiplier and the costs of
linear inversion in the real coefficients. The complementary rows are
coordinate evaluations, so their fractional parts are the original
gates. The passive digits encode the integers in the tests and the
integer parts of the remaining coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Pivot
variable {r s m l d q A t p : ℕ}

def combine (c : Vec l) (P : Fin l → BiAffine r s) : BiAffine r s where
  const := ∑ i, c i * (P i).const
  left := ∑ i, c i • (P i).left
  right := ∑ i, c i • (P i).right
  bil := ∑ i, c i • (P i).bil

lemma eval_combine (c : Vec l) (P : Fin l → BiAffine r s) (z : Vec r) (y : Vec s) :
    (combine c P).eval z y = ∑ i, c i * (P i).eval z y := by
  simp only [combine,BiAffine.eval,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_add,sum_add_distrib]

def values (a : Fin m → Fin d) (f : Vec d) : Vec m := fun j => Int.fract (f (a j))

def places (a : Fin m → Fin d) (f : Vec d) (z : Fin l → ℤ) : Fin m ⊕ Fin l → ℤ :=
  Sum.elim (fun j => ⌊f (a j)⌋) z

lemma places_bound {f : Vec d} (a : Fin m → Fin d) {z : Fin l → ℤ} {n : ℕ}
    (hf : ∀ i, |f i| ≤ 2^n) (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    ∀ i, (places a f z i).natAbs ≤ 2^(n+1) := by
  rintro (i|i)
  · exact floor_bound (hf _)
  exact (hz i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

lemma decode {u : Vec d} {a : Fin m → Fin d} {b : Vec m} {v : Fin l → Fin d → ℤ}
    {c : Vec l} (hc : ∑ i, c i • row (v i) = u - (∑ j, b j • axis (a j)))
    (hq : 1 ≤ q) (P : Fin l → BiAffine r s) (x : Vec r) (y : Vec s) (f : Vec d)
    (z : Fin l → ℤ)
    (hv : ∀ i, (q:ℝ)*(∑ j, (v i j:ℝ)*f j) = (P i).eval x y + z i) :
    let α := fun i => c i / (q:ℝ)
    ∑ i, u i*f i = (combine α P).eval x y + (∑ i, b i * values a f i) +
      ∑ i, Sum.elim b α i * (places a f z i:ℝ) := by
  intro α
  have he (i) : c i * (∑ j, (v i j:ℝ)*f j) =
      α i * (P i).eval x y + α i * z i := by
    rw [← mul_add,← hv,← mul_assoc]
    exact congrArg (· * _) (div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)).symm
  have hdecomp : ∑ i, b i * f (a i) =
      (∑ i, b i * values a f i) + ∑ i, b i * (⌊f (a i)⌋:ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [values,Int.fract,mul_sub,sub_add_cancel])
  rw [eval_expansion hc,hdecomp,eval_combine,Fintype.sum_sum_type]
  simp only [he,sum_add_distrib,places,Sum.elim_inl,Sum.elim_inr]
  ring

theorem refined (ht : 2 ≤ t)
    (S : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d)
    (hd : d ≤ A*t^9) (hf : ∀ a x, S (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^9))
    (hc : ∀ a x, S (a,x) → ∀ i, ∃ z : ℤ, f a x i - (Q i).eval (Z a) (Y x) = z)
    (h : Resolved A t S Z Y f) (U : Vec d) :
    ∃ m l : ℕ, ∃ (U' : Vec m) (W : Vec l) (P : BiAffine r s) (Q' : Fin m → BiAffine r s),
      m ≤ 4*A*t^8 ∧ l ≤ 2*A*(A+1)*t^10 ∧
      Refined (t^8) S (fun a x => ∑ i, U i*f a x i) Z Y U' W P Q' := by
  obtain ⟨q,T,hq,_,hsize,hb,hread⟩ := h
  obtain ⟨m,a,hi,hm,hs⟩ := complete T
  have hactive := count hi hm ht hd hsize hb
  obtain ⟨b,hb'⟩ := hs U
  obtain ⟨l,hl,v,hv,hrows⟩ := rows T
  obtain ⟨c,he⟩ := hrows _ hb'
  choose P hP using fun i => hread (v i) (hv i)
  let α := fun i => c i / (q:ℝ)
  have hI : Fintype.card (Fin m ⊕ Fin l) ≤ 2*A*t^9 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,mul_assoc,two_mul]
    exact Nat.add_le_add (hm.trans hd) (hl.trans hd)
  obtain ⟨L,hL,W,hW⟩ := moderate_split ht hI (Sum.elim b α)
  refine ⟨m,L,b,W,combine α P,Q ∘ a,hactive,hL,?_⟩
  intro u x hx
  choose z hz htest using fun i => hP i u x hx
  obtain ⟨w,hw,hw'⟩ := hW _ (places_bound a (hf u x hx) hz)
  refine ⟨values a (f u x),w,?_,?_,hw,?_⟩
  · intro i
    rw [values,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le.trans (one_le_pow₀ (by norm_num))
  · intro i
    obtain ⟨j,hj⟩ := hc u x hx (a i)
    refine ⟨j-⌊f u x (a i)⌋,?_⟩
    rw [Function.comp_apply,values,Int.fract,Int.cast_sub,← hj]
    ring
  rw [← hw']
  exact decode he hq P _ _ _ z htest

end Pivot

theorem finish : Finish := by
  intro A hA
  let C := 4*A + 2*A*(A+1)
  refine ⟨C,by unfold C;omega,?_⟩
  intro t ht p r s d S Z Y Q f hd hf hc h U
  obtain ⟨m,l,U',W,P,Q',hm,hl,hR⟩ := Pivot.refined ht S Z Y Q f hd hf hc h U
  refine ⟨m,l,U',W,P,Q',hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    hl.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),?_⟩
  intro a x hx
  obtain ⟨v,w,hv,hq,hw,he⟩ := hR a x hx
  have hle : t^8 ≤ C*t^8 := Nat.le_mul_of_pos_left _ (by unfold C;omega)
  exact ⟨v,w,fun i => (hv i).trans (pow_le_pow_right₀ (by norm_num) hle),hq,
    fun i => (hw i).trans (Nat.pow_le_pow_right (by decide) hle),he⟩

#print Finish
#print axioms Pivot.refined
#print axioms finish
end Cyclic.Orders.NearFour.Exact
end
