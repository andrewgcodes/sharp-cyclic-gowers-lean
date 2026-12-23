import OrdersStarTensor

/-! Only the differences within a tag class have to satisfy the
prescribed conditions. For hidden words the tag is their integer
part, conditional on the ordinary tensor. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {X I Y : Type} {n m : ℕ} {R S : X → X → Prop}

def Price (n : ℕ) (R : X → X → Prop) :=
  ∃ c : X → Fin (2^n), ∀ x y, c x = c y → R x y

lemma price_of [Fintype Y] (c : X → Y) (hc : Fintype.card Y ≤ 2^n)
    (h : ∀ x y, c x = c y → R x y) : Price n R := by
  obtain ⟨f⟩ : Nonempty (Y ↪ Fin (2^n)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  exact ⟨f ∘ c, fun x y e => h x y (f.injective e)⟩

lemma Price.both (hr : Price n R) (hs : Price m S) :
    Price (n+m) (fun x y => R x y ∧ S x y) := by
  obtain ⟨f,hf⟩ := hr
  obtain ⟨g,hg⟩ := hs
  refine price_of (fun x => (f x,g x)) (by simp [pow_add]) (fun x y e => ?_)
  exact ⟨hf x y (congrArg Prod.fst e),hg x y (congrArg Prod.snd e)⟩

lemma Price.weaken (hr : Price n R) (h : n ≤ m) (h' : ∀ x y, R x y → S x y) :
    Price m S := by
  obtain ⟨f,hf⟩ := hr
  exact price_of f (by rw [Fintype.card_fin];exact Nat.pow_le_pow_right (by decide) h)
    fun x y e => h' x y (hf x y e)

theorem Price.fibre [Fintype X] [Nonempty X] (hr : Price n R) :
    ∃ A : X → Prop, eps n ≤ pr A ∧ ∀ x y, A x → A y → R x y := by
  obtain ⟨f,hf⟩ := hr
  obtain ⟨i,hi⟩ := Ordered.freeze_tag f (P:=fun _ => True)
    (show eps 0 ≤ pr (fun _ : X => True) by rw [Cube.pr_true];norm_num [eps])
  rw [zero_add] at hi
  exact ⟨_,hi,fun x y a b => hf x y (a.1.trans b.1.symm)⟩

theorem bounded_price [Fintype I] (f : X → I → ℝ) (hb : ∀ x, Bounded n (f x)) :
    Price ((n+2)*Fintype.card I)
      (fun x y => Integral (f x - f y) → f x = f y) := by
  have h (x : X) : ∃ z : I → Digit n, decode z (f x) = f x :=
    encode (hb x) (by rw [sub_self];exact Integral.zero)
  choose z hz using h
  refine price_of z (by rw [Fintype.card_fun,pow_mul];exact Nat.pow_le_pow_left (digit_bound n) _)
    (fun x y hxy hi => ?_)
  funext i
  obtain ⟨a,ha⟩ := hi i
  rw [Pi.sub_apply,sub_eq_iff_eq_add'] at ha
  have hc : Int.fract (f x i) = Int.fract (f y i) := by rw [ha,Int.fract_add_intCast]
  exact (congrFun (hz x) i).symm.trans ((by rw [decode,hxy,hc];rfl :
    decode (z x) (f x) i = decode (z y) (f y) i).trans (congrFun (hz y) i))

#print axioms Price.fibre
#print axioms bounded_price
end Cyclic.Orders.Joint.Menu
end
