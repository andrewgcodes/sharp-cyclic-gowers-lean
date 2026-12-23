import OrdersOrderedBasic
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

variable [AddCommGroup V]

def fixAt (F : Row m H V) (i : Fin m) (a : H) : Row m H V :=
  fun p => F (Function.update p i a)

omit [AddCommGroup V] in
theorem slice_fixAt_zero (F : Row (m+1) H V) (a b : H) :
    slice (fixAt F 0 a) b = slice F a := by
  funext p
  simp only [slice,fixAt,Fin.update_cons_zero]

omit [AddCommGroup V] in
theorem slice_fixAt_succ (F : Row (m+1) H V) (i : Fin m) (a b : H) :
    slice (fixAt F i.succ a) b = fixAt (slice F b) i a := by
  funext p
  simp only [slice,fixAt,Fin.cons_update]

theorem PrefixErr.fix {E : V → Prop} (h : E 0) (F : Row m H V) (i : Fin m) (a : H) :
    PrefixErr m l E (fixAt F i a) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨fun _ => slice F a,fun t => ⟨⟨0,by positivity⟩,?_⟩⟩
      simp only [slice_fixAt_zero,sub_self]
      exact PrefixErr.zero h
    | succ i =>
      refine ⟨fun _ => 0,fun t => ⟨⟨0,by positivity⟩,?_⟩⟩
      simp only [slice_fixAt_succ,sub_zero]
      exact ih _ _

theorem D.fix (F : Row r H V) (i : Fin r) (a : H) : D r l (fixAt F i a) :=
  PrefixErr.fix (V := V) (l := l) (E := fun v : V => v = 0) rfl F i a

theorem E.fix (F : Tab m r H V) (i : Fin m) (a : H) : E m r l (fixAt F i a) :=
  PrefixErr.fix BottomErr.zero F i a

variable [AddCommGroup H]
theorem PrefixOK.fix {R E : V → Prop} (hr : R 0) (he : E 0)
    {F : Row m H V} (h : PrefixOK m l R E F) (i : Fin m) (a : H) :
    PrefixOK m l R E (fixAt F i a) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨hs,_⟩ := h
    cases i using Fin.cases with
    | zero =>
      refine ⟨fun t => by rw [slice_fixAt_zero];exact hs a,fun _ => slice F a,
        fun _ => hs a,fun t u => ⟨⟨0,by positivity⟩,?_⟩⟩
      simp only [slice_fixAt_zero,add_sub_cancel_right,sub_self]
      exact PrefixErr.zero he
    | succ i =>
      refine ⟨fun t => by rw [slice_fixAt_succ];exact ih (hs t) i,fun _ => 0,
        fun _ => PrefixOK.zero hr he,fun t u => ⟨⟨0,by positivity⟩,?_⟩⟩
      simp only [slice_fixAt_succ,sub_zero]
      exact PrefixErr.fix he (slice F t + slice F u - slice F (t+u)) i a

theorem A.fix {F : Row r H V} (hf : A r l F) (i : Fin r) (a : H) : A r l (fixAt F i a) :=
  PrefixOK.fix (R := fun _ => True) (V := V) (l := l) (E := fun v : V => v = 0) trivial rfl hf i a

theorem B.fix {F : Tab m r H V} (hf : B m r l F) (i : Fin m) (a : H) : B m r l (fixAt F i a) :=
  PrefixOK.fix Bottom.zero BottomErr.zero hf i a

end Cyclic.Orders.Ordered
end
