import OrdersShortAgreementTower

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate
open Cube Counting
variable {F D : Finset (H → ℝ)} {T : Finset (X →+ H)} {S : Finset H}

/-- Count collected coefficient rows instead of enumerating words. -/
lemma collected (S : Finset H) (L : ℕ) :
    ∃ B : Finset H, B.card ≤ 2^((L+2)*S.card) ∧ ∀ x, Span S (2^L) x → x ∈ B := by
  let I := Icc (-(2:ℤ)^L) ((2:ℤ)^L)
  let eval : (↥S → ↥I) → H := fun z => ∑ i, (z i).val • i.val
  refine ⟨univ.image eval,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,pow_mul]
    apply Nat.pow_le_pow_left
    rw [show I = Icc _ _ from rfl,Int.card_Icc,pow_add,pow_two]
    have ht : 0 < (2:ℤ)^L := by positivity
    rw [Int.toNat_le]
    push_cast
    linarith
  intro x hx
  obtain ⟨z,hz,he⟩ := hx.destr (Subtype.val : ↥S → H) (fun a ha => ⟨⟨a,ha⟩,rfl⟩)
  have hi (i : ↥S) : z i ∈ I := mem_Icc.mpr (abs_le.mp (by simpa using hz i))
  exact mem_image.mpr ⟨fun i => ⟨z i,hi i⟩,mem_univ _,he.symm⟩

def basis (T : Finset (X →+ H)) (S : Finset H) : Finset (X → H) :=
  S.image (fun s _ => s) ∪ T.image (fun (t : X →+ H) x => t x)

def family (e : ℕ) (F : Finset (H → ℝ)) (T : Finset (X →+ H)) (S : Finset H) :
    Finset (X → ℝ) :=
  (F ×ˢ forms (basis T S) e).image fun p x => p.1 (p.2 x)

lemma family_card (ht : T.card ≤ L) (hs : S.card ≤ L) (hf : F.card ≤ L) (e : ℕ) :
    (family e F T S).card ≤ L*(1+2*(L+L))^e := by
  have ha : (basis T S).card ≤ L+L :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans ht))
  unfold family
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul hf ((forms_card _ _).trans (Nat.pow_le_pow_left (by omega) _))

def atX (H : Type) [AddCommGroup H] (x : X) : (X → H) →+ H where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lift_family {x : X} {z : ℝ} (hz : N e L F (S ∪ args T x) z) :
    ∃ V, Span (family e F T S) (2^L) V ∧ V x = z := by
  apply Span.lift hz (φ := atX ℝ x)
  intro b hb
  obtain ⟨f,hf,u,hu,rfl⟩ := mem_generators.mp hb
  have hs : ∀ a ∈ S ∪ args T x, ∃ t ∈ basis T S, atX H x t = a := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact ⟨fun _ => a,mem_union_left _ (mem_image_of_mem _ ha),rfl⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact ⟨t,mem_union_right _ (mem_image_of_mem _ ht),rfl⟩
  obtain ⟨t,ht,rfl⟩ := hu.lift hs
  exact ⟨_,mem_image.mpr ⟨(f,t),mem_product.mpr ⟨hf,mem_forms.mpr ht⟩,rfl⟩,rfl⟩

lemma eval_zero {V : X → ℝ} (hv : Span (family e F T S) (2^L) V) :
    N e L F S (V 0) := by
  have he (g) (hg : g ∈ family e F T S) : Span (generators e F S) 1 (atX ℝ 0 g) := by
    obtain ⟨⟨f,t⟩,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨hf,ht⟩ := mem_product.mp hp
    have ht' : Span S (e*1) (t 0) := by
      apply (mem_forms.mp ht).transfer (φ := atX H 0)
      intro a ha
      rcases mem_union.mp ha with ha|ha
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
        exact .atom hs
      obtain ⟨φ,_,rfl⟩ := mem_image.mp ha
      change Span S 1 (φ 0)
      rw [map_zero];exact .nil
    rw [mul_one] at ht'
    exact .atom (mem_generators.mpr ⟨f,hf,t 0,ht',rfl⟩)
  exact (hv.transfer he).mono (by rw [mul_one])

def bins (e L : ℕ) := L+(L+2)*(L*(1+2*(L+L))^e)

theorem freeze [Fintype X] (ht : T.card ≤ L) (hs : S.card ≤ L) (hf : F.card ≤ L)
    {z : ℝ} (hz : eps L ≤ pr (fun x : X => N e L F (S ∪ args T x) z)) :
    ∃ V, Span (family e F T S) (2^L) V ∧ eps (bins e L) ≤ pr (fun x => V x = z) := by
  obtain ⟨B,hb,hB⟩ := collected (family e F T S) L
  let m := (L+2)*(L*(1+2*(L+L))^e)
  have hcard : len B ≤ (2:ℝ)^m := by
    have ht' : B.card ≤ 2^m := hb.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (family_card ht hs hf e)))
    unfold len;exact_mod_cast ht'
  let P (V : X → ℝ) (x : X) := Span (family e F T S) (2^L) V ∧ V x = z
  have h : eps L ≤ pr (fun x => ∃ V ∈ B, P V x) := by
    apply hz.trans
    apply pr_mono
    intro x hx
    obtain ⟨V,hv,he⟩ := lift_family hx
    exact ⟨V,hB V hv,hv,he⟩
  obtain ⟨V,_,hv⟩ := pr_claim B P (by positivity) hcard (D := (2:ℝ)^L) (by positivity) h
  obtain ⟨x,hx⟩ := pr_exists ((by positivity : 0 < 1 / ((2:ℝ)^L * 2^m)).trans_le hv)
  refine ⟨V,hx.1,?_⟩
  rw [eps,bins,pow_add]
  exact hv.trans (pr_mono fun _ h => h.2)

end Propagate

end Cyclic.Orders.Agreement
end
