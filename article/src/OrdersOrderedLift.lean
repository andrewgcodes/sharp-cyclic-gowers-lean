import OrdersOrderedBasic
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

variable [AddCommGroup V]

theorem E.of_bottom {F : Tab m r H V} (h : ∀ p, BottomErr r l (F p)) : E m r l F := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    refine E_succ.mpr ⟨fun _ => 0, fun t => ⟨⟨0, by positivity⟩, ?_⟩⟩
    rw [sub_zero]
    exact ih fun p => h _

def snocTable (F : Row (m+1) H V) : Tab m 0 H V :=
  fun p x _ => F (Fin.snoc p x)

omit [AddCommGroup V] in
theorem snocTable_surjective : Function.Surjective (snocTable (m := m) (H := H) (V := V)) := by
  intro F
  refine ⟨fun p => F (Fin.init p) (p (Fin.last m)) Fin.elim0, ?_⟩
  funext p x z
  simp only [snocTable, Fin.init_snoc, Fin.snoc_last]
  rw [Subsingleton.elim z Fin.elim0]

omit [AddCommGroup V] in
theorem slice_snocTable (F : Row (m+1+1) H V) (t : H) :
    slice (snocTable F) t = snocTable (slice F t) := by
  funext p x z
  simp only [snocTable, slice, Fin.cons_snoc_eq_snoc_cons]

omit [AddCommGroup V] in
theorem slice_empty (F : Row 1 H V) (t : H) :
    slice F t Fin.elim0 = F (Fin.snoc (n := 0) Fin.elim0 t) := by
  rw [slice, Fin.snoc_zero]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem snocTable_err {F : Row (m+1) H V} :
    E m 0 l (snocTable F) ↔ D (m+1) l F := by
  induction m with
  | zero =>
    rw [D_succ, E_zero]
    constructor
    · rintro ⟨P,k,h⟩
      refine ⟨P,fun t => ⟨k t,D_zero.mpr ?_⟩⟩
      rw [Pi.sub_apply,slice_empty]
      exact congrFun (D_zero.mp h) t
    · rintro ⟨P,h⟩
      choose k hk using h
      refine ⟨P,k,D_zero.mpr ?_⟩
      funext t
      have hh := D_zero.mp (hk t)
      rw [Pi.sub_apply,slice_empty] at hh
      exact hh
  | succ m ih =>
    rw [E_succ,D_succ]
    constructor
    · rintro ⟨P,h⟩
      choose Q hQ using fun i => snocTable_surjective (P i)
      refine ⟨Q,fun t => ?_⟩
      obtain ⟨i,hi⟩ := h t
      rw [← hQ i,slice_snocTable] at hi
      exact ⟨i,ih.mp hi⟩
    · rintro ⟨P,h⟩
      refine ⟨fun i => snocTable (P i),fun t => ?_⟩
      obtain ⟨i,hi⟩ := h t
      rw [slice_snocTable]
      exact ⟨i,ih.mpr hi⟩

variable [AddCommGroup H]

theorem B.of_bottom {F : Tab m r H V} (h : ∀ p, Bottom r l (F p))
    (he : ∀ p, BottomErr r l (F p)) : B m r (3*l) F := by
  induction m with
  | zero => exact (h Fin.elim0).mono (by omega)
  | succ m ih =>
    refine B_succ.mpr ⟨fun _ => ih (fun _ => h _) (fun _ => he _),
      fun _ => 0,fun _ => B.zero,fun t u => ⟨⟨0, by positivity⟩, ?_⟩⟩
    rw [sub_zero]
    have hs (v : H) : E m r l (Ordered.slice F v) := E.of_bottom fun _ => he _
    exact (((hs t).add (hs u)).sub (hs (t+u))).mono (by omega)

theorem B.replace_bottom {F G : Tab m r H V} (hf : B m r l F) (hg : ∀ p, Bottom r l (G p))
    (he : ∀ p, BottomErr r l (G p - F p)) : B m r (7*l) G ∧ E m r l (G-F) := by
  have hh : B m r (3*(l+l)) (G-F) := B.of_bottom (fun p => (hg p).sub (hf.bottom p))
    (fun p => (he p).mono (by omega))
  have h' := hh.add hf
  rw [sub_add_cancel] at h'
  exact ⟨h'.mono (by omega), E.of_bottom he⟩

theorem snocTable_ok {F : Row (m+1) H V} :
    B m 0 l (snocTable F) ↔ A (m+1) l F := by
  induction m with
  | zero =>
    rw [A_succ,B_zero]
    constructor
    · rintro ⟨⟨P,h⟩,_⟩
      refine ⟨fun _ => A_zero,P,fun _ => A_zero,fun t u => ?_⟩
      obtain ⟨i,hi⟩ := h t u
      refine ⟨i, D_zero.mpr ?_⟩
      simp only [Pi.sub_apply, Pi.add_apply, slice_empty]
      exact sub_eq_zero.mpr (congrFun hi Fin.elim0)
    · rintro ⟨_,P,_,h⟩
      refine ⟨⟨P,fun t u => ?_⟩,A_zero⟩
      obtain ⟨i,hi⟩ := h t u
      refine ⟨i,?_⟩
      funext z
      rw [Subsingleton.elim z Fin.elim0]
      have hh := D_zero.mp hi
      simp only [Pi.sub_apply, Pi.add_apply, slice_empty] at hh
      exact sub_eq_zero.mp hh
  | succ m ih =>
    rw [B_succ,A_succ]
    simp only [slice_snocTable,ih]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨P,hP,h⟩
      choose Q hQ using fun i => snocTable_surjective (P i)
      refine ⟨Q,fun i => ih.mp (by rw [hQ]; exact hP i),fun t u => ?_⟩
      obtain ⟨i,hi⟩ := h t u
      rw [← hQ i] at hi
      exact ⟨i,snocTable_err.mp hi⟩
    · rintro ⟨P,hP,h⟩
      refine ⟨fun i => snocTable (P i),fun i => ih.mpr (hP i),fun t u => ?_⟩
      obtain ⟨i,hi⟩ := h t u
      exact ⟨i,snocTable_err.mpr hi⟩

end Cyclic.Orders.Ordered
end
