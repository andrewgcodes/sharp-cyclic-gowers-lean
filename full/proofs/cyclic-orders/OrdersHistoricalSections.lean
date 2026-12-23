import OrdersHistoricalRead

/-! Each axis needs only its two full pair sections at the
references. The ordinary tensor part of either section already
vanishes on the eventual measured words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {D E : Point H → Prop}
  {a b c : H} {R S T : H → H → V}

lemma pair_read {P : H → Prop} {f g : H → V} (hf : Freiman P f) (hg : Freiman P g) :
    Freiman P (fun x => (f x,g x)) := by
  intro x y z w hx hy hz hw e
  exact Prod.ext (hf x y z w hx hy hz hw e) (hg x y z w hx hy hz hw e)

lemma section_left {P : H → Prop} {A : H × H → Prop} (h : Separate A R)
    (ha : ∀ x, P x → A (x,a)) : Freiman P (fun x => R x a) :=
  fun x y z w hx hy hz hw => h.2 a x y z w (ha _ hx) (ha _ hy) (ha _ hz) (ha _ hw)

lemma section_right {P : H → Prop} {A : H × H → Prop} (h : Separate A R)
    (ha : ∀ x, P x → A (a,x)) : Freiman P (fun x => R a x) :=
  fun x y z w hx hy hz hw => h.1 a x y z w (ha _ hx) (ha _ hy) (ha _ hz) (ha _ hw)

theorem sections (hR : Separate (fstDom D) R) (hS : Separate (sndDom D) S)
    (hT : Separate (trdDom D) T) (h : ∀ z, E z → Cross D a b c z) :
    Freiman (axisDom (Equiv.refl _) E) (fun x => (S x c,T x b)) ∧
    Freiman (axisDom (rot H).symm E) (fun y => (R y c,T a y)) ∧
    Freiman (axisDom (rot H) E) (fun z => (R b z,S a z)) := by
  refine ⟨pair_read (section_left hS ?_) (section_left hT ?_),
    pair_read (section_left hR ?_) (section_right hT ?_),
    pair_read (section_right hR ?_) (section_right hS ?_)⟩
  · rintro x ⟨⟨y,z⟩,hz⟩
    exact ⟨y,(h (x,y,z) hz).2.1.1⟩
  · rintro x ⟨⟨y,z⟩,hz⟩
    exact ⟨z,(h (x,y,z) hz).1.2.1⟩
  · rintro y ⟨⟨z,x⟩,hz⟩
    exact ⟨x,(h (x,y,z) hz).2.1.1⟩
  · rintro y ⟨⟨z,x⟩,hz⟩
    exact ⟨z,(h (x,y,z) hz).1.1.2⟩
  · rintro z ⟨⟨x,y⟩,hz⟩
    exact ⟨x,(h (x,y,z) hz).1.2.1⟩
  rintro z ⟨⟨x,y⟩,hz⟩
  exact ⟨y,(h (x,y,z) hz).1.1.2⟩

omit [AddCommGroup H] in
theorem Cross.mono (h : ∀ z, D z → E z) {z} (hc : Cross D a b c z) :
    Cross E a b c z :=
  ⟨⟨⟨h _ hc.1.1.1,h _ hc.1.1.2⟩,⟨h _ hc.1.2.1,h _ hc.1.2.2⟩⟩,
    ⟨⟨h _ hc.2.1.1,h _ hc.2.1.2⟩,⟨h _ hc.2.2.1,h _ hc.2.2.2⟩⟩⟩

#print axioms sections
end Cyclic.Orders.Joint.Response
end
