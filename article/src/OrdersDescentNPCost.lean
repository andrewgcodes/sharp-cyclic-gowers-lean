import OrdersDescentNPBalls
import OrdersShortAgreementN

/-! From pointwise membership in a fixed nil-polynomial dictionary to
a cost bound on the entire function. For fixed affine arguments, every
generator can be lifted to one genuine precomposed nil-polynomial. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X ι : Type} [AddCommGroup H] [AddCommGroup X] {L e r : ℕ}

theorem npBalls_linear [Fintype ι] {F : ι → X → ℝ} (hF : ∀ i, NP e L (F i))
    {z : ι → X → ℤ} (hz : ∀ i x, |z i x| ≤ (2:ℤ)^L) {f : X → ℝ}
    (he : ∀ x, f x = ∑ i, (z i x:ℝ) * F i x) :
    (npBalls X e L).near (Fintype.card ι) f := by
  let P := fun i x => (z i x : ℝ) * F i x
  have hf : f = ∑ i, P i := funext fun x => (he x).trans (Finset.sum_apply x univ P).symm
  rw [hf]
  simpa only [card_univ,mul_one] using npBalls_sum (S := univ) (F := P)
    (fun i _ => npBalls_atom (hF i) (z i) (hz i))

namespace AffineCost
abbrev Arg (X H : Type) [AddCommGroup X] [AddCommGroup H] := (X →+ H) × H

def list (S : Finset H) (T : Finset (X →+ H)) : Finset (Arg X H) :=
  S.image (fun b => (0,b)) ∪ T.image (fun φ => (φ,0))

lemma card_list (S : Finset H) (T : Finset (X →+ H)) :
    (list S T).card ≤ S.card + T.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def ev (x : X) : Arg X H →+ H :=
  AddMonoidHom.mk' (fun p => p.2 + p.1 x) (by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,AddMonoidHom.add_apply]
    abel)

lemma lift {S : Finset H} {T : Finset (X →+ H)} {x : X} {u : H}
    (h : Span (S ∪ args T x) e u) :
    ∃ p ∈ forms (list S T) e, ev x p = u := by
  obtain ⟨p,hp,he⟩ := h.lift (φ := ev x) (T := list S T) (by
    intro a ha
    rcases mem_union.mp ha with h | h
    · exact ⟨(0,a),mem_union_left _ (mem_image_of_mem _ h),add_zero _⟩
    · obtain ⟨φ,hφ,rfl⟩ := mem_image.mp h
      exact ⟨(φ,0),mem_union_right _ (mem_image_of_mem _ hφ),zero_add _⟩)
  exact ⟨p,mem_forms.mpr hp,he⟩

end AffineCost

open AffineCost in
theorem npBalls_of_N {F : Finset (H → ℝ)} {S : Finset H} {T : Finset (X →+ H)}
    {f : X → ℝ} (hF : Dict e L F) (hf : ∀ x, N e L F (S ∪ args T x) (f x)) :
    (npBalls X e L).near (L*(1+2*(S.card+T.card))^e) f := by
  let A := forms (list S T) e
  let I := ↥F × ↥A
  let g (i : I) (x : X) := i.1.val (ev x i.2.val)
  have hg (i : I) : NP e L (g i) :=
    (hF.2 i.1.val i.1.property).comp_add i.2.val.1 i.2.val.2
  have hrep (x : X) : ∃ z : I → ℤ, (∀ i, |z i| ≤ (2:ℤ)^L) ∧
      f x = ∑ i, (z i : ℝ) * g i x := by
    obtain ⟨z,hz,he⟩ := Span.destr (hf x) (fun i => g i x) (by
      intro a ha
      obtain ⟨u,hu,y,hy,rfl⟩ := mem_generators.mp ha
      obtain ⟨p,hp,hpx⟩ := AffineCost.lift hy
      refine ⟨(⟨u,hu⟩,⟨p,hp⟩),?_⟩
      exact congrArg u hpx)
    exact ⟨z,by simpa using hz,by simpa only [zsmul_eq_mul] using he⟩
  choose z hz he using hrep
  refine (npBalls X e L).mono ?_ (npBalls_linear hg (z := fun i x => z x i)
    (fun i x => hz x i) he)
  unfold I
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
  exact Nat.mul_le_mul hF.1 ((forms_card _ _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_list S T)) _) _))

theorem npBalls_of_single {F : Finset (H → ℝ)} {f : H → ℝ} (hF : Dict e L F)
    (hf : ∀ x, N e L F {x} (f x)) :
    (npBalls H e L).near (L*3^e) f := by
  have h := npBalls_of_N (S := ∅) (T := {AddMonoidHom.id H}) (f := f)
    hF (by simpa [args] using hf)
  simpa using h

theorem npBalls_of_single_pow {F : Finset (H → ℝ)} {f : H → ℝ} (hL : 2 ≤ L)
    (hF : Dict e L F) (hf : ∀ x, N e L F {x} (f x)) :
    (npBalls H e L).near (L^(2*e+1)) f := by
  apply (npBalls H e L).mono _ (npBalls_of_single hF hf)
  rw [pow_succ',pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

theorem npBalls_of_N_pow {F : Finset (H → ℝ)} {S : Finset H} {T : Finset (X →+ H)}
    {f : X → ℝ} (hL : 2 ≤ L) (hF : Dict e L F) (hS : S.card ≤ L) (hT : T.card ≤ L)
    (hf : ∀ x, N e L F (S ∪ args T x) (f x)) :
    (npBalls X e L).near (L^(4*e+1)) f := by
  apply (npBalls X e L).mono _ (npBalls_of_N hF hf)
  rw [pow_succ',pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h₈ : 8 ≤ L^3 := (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_left hL _)
  rw [show 4 = 3+1 from rfl,pow_succ]
  nlinarith only [Nat.mul_le_mul_right L h₈,hS,hT,hL]

#print axioms npBalls_of_N
#print axioms npBalls_of_single_pow
#print axioms npBalls_of_N_pow
end Cyclic.Orders.Agreement
end
