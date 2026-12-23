import OrdersDenomLowerRigidity

/-! Elementary commutators in the multiaffine shift model. Translating
one coordinate of a monomial deletes precisely its block, so no
multiplicities occur in either height convention. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

namespace Height
open Rigidity
open scoped commutatorElement

def clock (a : Vec (m*r)) := point a (0 : Coeff m r)

lemma clock_add (a b : Vec (m*r)) : clock a * clock b = clock (m:=m) (r:=r) (a+b) := by
  simp only [clock,point_mul,zero_shift,add_zero]

lemma clock_inv (a : Vec (m*r)) : (clock (m:=m) (r:=r) a)⁻¹ = clock (m:=m) (r:=r) (-a) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [clock_add,neg_add_cancel]
  exact poly_zero

lemma clock_comm (a : Vec (m*r)) (P : Coeff m r) :
    ⁅clock a,poly P⁆ = poly (shift P (-a) - P) := by
  rw [commutatorElement_def,poly_sub,← poly_conj (-a) P 0]
  change clock a * poly P * (clock a)⁻¹ * _ = (clock (-a))⁻¹ * poly P * clock (-a) * _
  rw [clock_inv,clock_inv,neg_neg]

lemma axis_time (j : Fin (m*r)) (s : ℝ) :
    (model m r).ofVec (axis (key (.time j : Slot m r)) s) = clock (m:=m) (r:=r) (axis j s) := by
  apply (model m r).ofVec.injective
  change axis _ _ = pack (⟨axis j s,0⟩ : Elt m r)
  funext i; revert i
  refine keys ?_
  intro x
  rw [pack_key,axis]
  cases x <;> simp [get,key_injective.eq_iff,axis]

lemma axis_coeff (α : Label m r) (s : ℝ) :
    (model m r).ofVec (axis (key (.coeff α)) s) = poly (Pi.single α s) := by
  apply (model m r).ofVec.injective
  change axis _ _ = pack (⟨0,Pi.single α s⟩ : Elt m r)
  funext i; revert i
  refine keys ?_
  intro x
  rw [pack_key,axis]
  cases x <;> simp [get,key_injective.eq_iff,Pi.single_apply]

lemma clock_single (i : Fin m) (j : Fin r) (α : Label m r) (s t : ℝ) :
    ⁅clock (axis (idx i j) s),poly (Pi.single α t)⁆ =
      if α i = some j then poly (Pi.single (Function.update α i none) (-(s*t))) else 1 := by
  rw [clock_comm,show -axis (idx i j) s = axis (idx i j) (-s) by
    funext k; simp [axis,neg_ite]]
  have hh (β : Label m r) (hb : β i = none) :
      Function.update β i (some j) = α ↔ α i = some j ∧ β = Function.update α i none := by
    constructor
    · rintro rfl
      simp [Function.update_idem,← hb]
    rintro ⟨ha,rfl⟩
    rw [Function.update_idem,← ha,Function.update_eq_self]
  split
  next h =>
    apply congrArg poly
    funext β
    rw [shift_axis_coeff]
    by_cases hb : β i = none
    · simp [hb,Pi.single_apply,hh β hb,h,ite_mul,mul_comm t s,neg_ite]
    have he : β ≠ Function.update α i none := fun he => hb (he ▸ Function.update_self ..)
    rw [if_neg hb,Pi.single_eq_of_ne he]
  next h =>
    rw [← poly_zero (m:=m) (r:=r)]
    apply congrArg poly
    funext β
    rw [shift_axis_coeff]
    by_cases hb : β i = none
    · simp [hb,hh β hb,h]
    rw [if_neg hb,Pi.zero_apply]

def Signed (i j : Slot m r) := ∀ l : Fin (dim m r),
    ∃ c : ℝ, (c = 0 ∨ c = 1 ∨ c = -1) ∧
      ∀ s t, (model m r).comm (axis (key i) s) (axis (key j) t) l = c*s*t

lemma coeff_time (u : Fin (m*r)) (α : Label m r) (s t : ℝ) :
    (model m r).comm (axis (key (.time u : Slot m r)) s) (axis (key (.coeff α)) t) =
      let p := finProdFinEquiv.symm u
      if α p.1 = some p.2 then axis (key (.coeff (Function.update α p.1 none))) (-(s*t))
      else 0 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m:=m) (n:=r)).surjective u
  simp only [Equiv.symm_apply_apply]
  apply (model m r).ofVec.injective
  rw [Model.comm_eq,axis_time,axis_coeff,← show idx i j = finProdFinEquiv (i,j) from rfl,clock_single]
  split
  · rw [axis_coeff]
  rfl

lemma comm_flip (x y : Vec (dim m r)) :
    (model m r).comm x y = (model m r).inv ((model m r).comm y x) := by
  simp only [Model.comm,Model.inv_prod,Model.inv_inv]

lemma signed (a b : Slot m r) : Signed a b := by
  intro l
  cases a with
  | time u =>
    cases b with
    | time v =>
      refine ⟨0,Or.inl rfl,fun s t => ?_⟩
      have he : (model m r).comm (axis (key (.time u : Slot m r)) s)
          (axis (key (.time v : Slot m r)) t) = 0 := by
        apply (model m r).ofVec.injective
        rw [Model.comm_eq,axis_time,axis_time,show (model m r).ofVec 0 = 1 from rfl,commutatorElement_eq_one_iff_mul_comm,
          clock_add,clock_add,add_comm]
      rw [he,Pi.zero_apply,zero_mul,zero_mul]
    | coeff α =>
      let p := finProdFinEquiv.symm u
      by_cases h : α p.1 = some p.2 ∧ l = key (.coeff (Function.update α p.1 none))
      · exact ⟨-1,Or.inr (Or.inr rfl),fun s t => by rw [coeff_time,if_pos h.1,h.2,axis_self,neg_one_mul,neg_mul]⟩
      refine ⟨0,Or.inl rfl,fun s t => ?_⟩
      simp only [coeff_time]
      split
      next he => rw [axis,if_neg (fun e => h ⟨he,e⟩),zero_mul,zero_mul]
      next => simp
  | coeff α =>
    cases b with
    | time u =>
      let p := finProdFinEquiv.symm u
      by_cases h : α p.1 = some p.2 ∧ l = key (.coeff (Function.update α p.1 none))
      · exact ⟨1,Or.inr (Or.inl rfl),fun s t => by
          rw [comm_flip,coeff_time,if_pos h.1,Model.inv_axis,h.2,axis_self,neg_neg,one_mul,mul_comm]⟩
      refine ⟨0,Or.inl rfl,fun s t => ?_⟩
      rw [comm_flip,coeff_time]
      dsimp only
      split
      next he => rw [Model.inv_axis,axis,if_neg (fun e => h ⟨he,e⟩),zero_mul,zero_mul]
      next => simp
    | coeff β =>
      refine ⟨0,Or.inl rfl,fun s t => ?_⟩
      have he : (model m r).comm (axis (key (.coeff α)) s)
          (axis (key (.coeff β)) t) = 0 := by
        apply (model m r).ofVec.injective
        rw [Model.comm_eq,axis_coeff,axis_coeff,show (model m r).ofVec 0 = 1 from rfl,commutatorElement_eq_one_iff_mul_comm,
          ← poly_add,← poly_add,add_comm]
      rw [he,Pi.zero_apply,zero_mul,zero_mul]

end Height

theorem heights (m r : ℕ) :
    (model m r).Rationality 1 ∧ (model m r).PresentationHeight 1 := by
  have he (i j k : Fin (dim m r)) :
      ∃ c : ℝ, (c = 0 ∨ c = 1 ∨ c = -1) ∧
        ∀ s t, (model m r).comm (axis i s) (axis j t) k = c*s*t := by
    revert i j
    exact keys fun a => keys fun b => Height.signed a b k
  have hd (a : ℝ) : deriv (fun t : ℝ => a*t) 0 = a := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul a).deriv
  constructor
  · intro i j k
    obtain ⟨c,hc,h⟩ := he i j k
    have hb : (model m r).bracket i j k = c := by simp only [Model.bracket,h,hd]
    rw [hb]
    rcases hc with rfl|rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  · intro i j k
    obtain ⟨c,hc,h⟩ := he i j k
    rw [h,mul_one,mul_one]
    rcases hc with rfl|rfl|rfl <;> norm_num

#print axioms heights
end Cyclic.Orders.Nil.Lower
end
