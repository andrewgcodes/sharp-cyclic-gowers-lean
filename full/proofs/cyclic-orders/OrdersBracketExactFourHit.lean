import OrdersBracketNearFour
import OrdersPeel

/-! Move the stable set into an arbitrary dense projection. One
joint defect class makes the translation preserve exact differences.
The set of close pairs is fixed before any output functions. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable [NeZero p] {Y : ZMod p → Vec r} {S : ZMod p → Prop}

def localSpan (S : ZMod p → Prop) (Y : ZMod p → Vec r) (m : ℕ) :
    Submodule ℤ (Vec r) :=
  Submodule.span ℤ {u | ∃ x y, S x ∧ S y ∧ ‖Y x - Y y‖ ≤ eps m ∧ u = Y x - Y y}

def quotientTag (S : ZMod p → Prop) (Y : ZMod p → Vec r) (m : ℕ)
    (x : ZMod p) := (localSpan S Y m).mkQ (Y x)

lemma word_mem {z : Vec r} (h : AWord (quotientTag S Y m) Y B z) :
    z ∈ localSpan S Y m := by
  obtain ⟨w,hw,_,rfl⟩ := h.witness
  have he := hw.eval_eq_zero (quotientTag S Y m) (fun _ _ h => h)
  let f := (localSpan S Y m).mkQ
  have hz : f (w.eval Y) = 0 := (Formal.eval_map w f.toAddMonoidHom Y).symm.trans he
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

lemma defect_card (hY : Lifts n Y) (x : ZMod p) :
    (Cube.values (fun y => defect Y (x,y))).card ≤ 2^n := by
  have h : ∀ {X T W : Type} [Fintype X] [Fintype T] (u : X → T) (v : T → W),
      (Cube.values (fun x => v (u x))).card ≤ (Cube.values v).card := by
    intro X T W _ _ u v
    apply card_le_card
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ (u y))
  exact (h (fun y => (x,y)) (defect Y)).trans hY.regular

theorem hit (hY : Lifts n Y) (hs : StableGrid n Y) (hS : eps n ≤ Cube.pr S)
    {χ : Fin r → ZMod p} (hχ : ∀ x, (x,Y x) ∈ graph χ) (m : ℕ) :
    ∃ E : Finset (ZMod p), Fintype.card (ZMod p) ≤ 2^(3*n) * E.card ∧
      Useful (m+n) χ Y (quotientTag S Y m) E := by
  obtain ⟨D,hD,hstable⟩ := hs
  let T := univ.filter S
  have ht : eps n ≤ Cube.pr (· ∈ T) := by simpa [T] using hS
  have hcard := pr_card ht
  obtain ⟨x,U,hu,hu'⟩ := dense_translate (pr_card hD) (fun y : ↥T => y.val)
  let V := U.image Subtype.val
  have hV : Fintype.card (ZMod p) ≤ (2^n*2^n)*V.card := by
    rw [show V.card = U.card from card_image_of_injective _ Subtype.val_injective,mul_assoc]
    rw [Fintype.card_coe] at hu
    exact hcard.trans (Nat.mul_le_mul_left _ hu)
  have hv (y) (hy : y ∈ V) : S y ∧ x+y ∈ D := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact ⟨(mem_filter.mp a.property).2,hu' a ha⟩
  obtain ⟨E,hE,hb,he⟩ := single_tag hV _ (defect_card hY x)
  rw [← pow_add,← pow_add,show n+n+n = 3*n by omega] at hb
  refine ⟨E,hb,fun u h₁ v h₂ y hy hn => ?_⟩
  obtain ⟨huS,huD⟩ := hv _ (hE h₁)
  obtain ⟨hvS,hvD⟩ := hv _ (hE h₂)
  have hreal : Realizes Y (x+u-(x+v)) y := by
    rw [add_sub_add_left_eq_sub]
    exact realize (hχ _) hy
  have hsmall : Y (x+u) - Y (x+v) = y :=
    hstable _ huD _ hvD _ hreal (hn.trans (eps_le (by omega)))
  have hdef := he u h₁ v h₂
  change Y x + Y u - Y (x+u) = Y x + Y v - Y (x+v) at hdef
  have heq : Y u - Y v = y := by
    calc
      _ = (Y x + Y u - Y (x+u)) - (Y x + Y v - Y (x+v)) + (Y (x+u) - Y (x+v)) := by abel
      _ = _ := by rw [hdef,sub_self,zero_add,hsmall]
  apply AWord.edge (x := u) (y := v) _ heq
  unfold quotientTag
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span ⟨u,v,huS,hvS,by rw [heq]; exact hn.trans (eps_le (by omega)),rfl⟩

#print axioms hit
#print axioms word_mem
end Rechart
end Cyclic.Orders.NearFour.Exact
end
