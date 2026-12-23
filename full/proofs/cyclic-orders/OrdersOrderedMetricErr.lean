import OrdersOrderedMetricTools
import OrdersCoefficientsDefs
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

variable [AddCommGroup V] [AddCommGroup U]
variable {Q R S : V → Prop} {F G : Tab m r H V}

theorem Err.mono (hf : Err m r n Q F) (hn : n ≤ j) (hq : ∀ x, Q x → R x) :
    Err m r j R F := by
  obtain ⟨f,hf,he⟩ := hf
  exact ⟨f,hf.mono hn,fun p x z => hq _ (he p x z)⟩

theorem Err.zero (hq : Q 0) : Err m r n Q (0 : Tab m r H V) :=
  ⟨0,E.zero,fun _ _ _ => by rw [sub_self]; exact hq⟩

theorem Err.of_exact (hf : E m r n F) (hq : Q 0) : Err m r n Q F :=
  ⟨F,hf,fun _ _ _ => by rw [sub_self]; exact hq⟩

theorem Err.map [Module ℚ V] [Module ℚ U] {P : U → Prop} (hf : Err m r n Q F)
    (A : V →ₗ[ℚ] U) (h : ∀ v, Q v → P (A v)) :
    Err m r n P (fun p x z => A (F p x z)) := by
  obtain ⟨f,hf,he⟩ := hf
  exact ⟨_,hf.map A,fun p x z => by rw [← map_sub]; exact h _ (he p x z)⟩

theorem Err.add (hf : Err m r n Q F) (hg : Err m r j R G)
    (h : ∀ x y, Q x → R y → S (x+y)) : Err m r (n+j) S (F+G) := by
  obtain ⟨f,hf,he⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨_,hf.add hg,fun p x z => ?_⟩
  simp only [Pi.add_apply,add_sub_add_comm]
  exact h _ _ (he p x z) (hg' p x z)

theorem Err.sub (hf : Err m r n Q F) (hg : Err m r j R G)
    (h : ∀ x y, Q x → R y → S (x-y)) : Err m r (n+j) S (F-G) := by
  obtain ⟨f,hf,he⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨_,hf.sub hg,fun p x z => ?_⟩
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact h _ _ (he p x z) (hg' p x z)

theorem err_bounds (C : Balls V) (m r : ℕ) :
    Bounds (fun n => Err (H := H) m r n (C.near n)) :=
  ⟨fun _ => Err.zero (C.zero _),fun hf hn => hf.mono hn (fun _ => C.mono hn),
    fun hf hg => hf.add hg (fun _ _ => C.triangle),
    fun hf hg => hf.sub hg (fun _ _ => C.minus)⟩

theorem err_succ {F : Tab (m+1) r H V} : Err (m+1) r n Q F ↔
    ∃ P : Ordered.Idx n → Tab m r H V, ∀ t, ∃ i, Err m r n Q (slice F t - P i) := by
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨P,hP⟩ := E_succ.mp hg
    refine ⟨P,fun t => ?_⟩
    obtain ⟨i,hi⟩ := hP t
    refine ⟨i,_,hi,fun p x z => ?_⟩
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
    exact he (Fin.cons t p) x z
  · rintro ⟨P,hP⟩
    choose i g hg he using hP
    refine ⟨glue (fun t => P (i t) + g t),E_succ.mpr ⟨P,fun t =>
      ⟨i t,by rw [slice_glue,add_sub_cancel_left]; exact hg t⟩⟩,?_⟩
    intro p x z
    simpa only [slice,glue,Pi.sub_apply,Pi.add_apply,Fin.cons_self_tail,sub_add_eq_sub_sub]
      using he (p 0) (Fin.tail p) x z

theorem err_zero {F : Tab 0 r H V} : Err 0 r n Q F ↔
    ∃ (P : Ordered.Idx n → Row r H V) (k : H → Ordered.Idx n),
      PrefixErr r n (fun v : H → V => ∀ x, Q (v x))
        (fun z x => F Fin.elim0 x z - P (k x) z) := by
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨P,k,hP⟩ := E_zero.mp hg
    refine ⟨P,k,repack hP ?_⟩
    intro z x
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
    exact he _ _ _
  · rintro ⟨P,k,hP⟩
    obtain ⟨g,hg,he⟩ := unpack hP
    refine ⟨fun _ x z => P (k x) z + g z x,E_zero.mpr ⟨P,k,?_⟩,?_⟩
    · simp only [add_sub_cancel_left]
      exact hg
    intro p x z
    rw [Subsingleton.elim p Fin.elim0]
    simpa only [Pi.sub_apply,sub_add_eq_sub_sub] using he z x

theorem err_prefix : Err m r n Q F ↔
    PrefixErr m n (fun f => Err 0 r n Q (fun _ => f)) F := by
  induction m with
  | zero =>
    have he : (fun _ : Fin 0 → H => F Fin.elim0) = F :=
      funext fun p => congrArg F (Subsingleton.elim _ p)
    change Err 0 r n Q F ↔ Err 0 r n Q (fun _ => F Fin.elim0)
    rw [he]
  | succ m ih => rw [err_succ,PrefixErr]; simp only [← ih]

end Cyclic.Orders.Coefficients
end
