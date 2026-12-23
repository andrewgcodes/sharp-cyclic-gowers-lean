import OrdersReturnNearFourDefs
import OrdersRectNearFourSample

/-! Joint finite tags. The number of replicas enters the bound only
through the number of joined tags. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Finset
open Cube (values)
open scoped Classical
set_option autoImplicit false
variable {H I J : Type} [Fintype H] {n m l : ℕ}

def Small (n : ℕ) (f : H → I) := (values f).card ≤ 2^n

lemma Small.mono {f : H → I} (hf : Small n f) (hl : n ≤ l) : Small l f :=
  le_trans hf (Nat.pow_le_pow_right (by decide) hl)

lemma Small.combine {K : Type} {f : H → I} {g : H → J}
    (hf : Small n f) (hg : Small m g) (op : I → J → K) :
    Small (n+m) (fun x => op (f x) (g x)) := by
  let : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  have hs : values (fun x => op (f x) (g x)) ⊆
      (values f ×ˢ values g).image (Function.uncurry op) := by
    apply image_subset_iff.mpr
    intro i _
    exact mem_image.mpr ⟨(f i,g i),mem_product.mpr ⟨Cube.value_mem _ _,Cube.value_mem _ _⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by
    rw [card_product,pow_add]; exact Nat.mul_le_mul hf hg))

lemma Small.add {f g : H → ℝ} (hf : Small n f) (hg : Small m g) :
    Small (n+m) (f+g) := hf.combine hg (· + ·)

lemma Small.sub {f g : H → ℝ} (hf : Small n f) (hg : Small m g) :
    Small (n+m) (f-g) := hf.combine hg (· - ·)

abbrev Labels (n : ℕ) := Fin (2^n)

def Enforce (n : ℕ) (P : Formal H → Prop) :=
  ∃ k : H → Labels n, ∀ w : Formal H, w.Valid k → P w

omit [Fintype H] in
lemma encode [Fintype I] (hI : Fintype.card I ≤ 2^n) (k : H → I)
    (P : Formal H → Prop) (h : ∀ w : Formal H, w.Valid k → P w) : Enforce n P := by
  let j : I → Labels n := Fin.castLE hI ∘ Fintype.equivFin I
  have hj : Function.Injective j := (Fin.castLE_injective _).comp (Fintype.equivFin I).injective
  exact ⟨j ∘ k,fun w hw => h w (hw.mono fun _ _ he => hj he)⟩

lemma Small.enforce {f : H → I} (hf : Small n f) :
    Enforce n (fun w => w.Valid f) := by
  let k := fun x => (⟨f x,Cube.value_mem _ _⟩ : values f)
  exact encode (by rw [Fintype.card_coe]; exact hf) k _
    (fun w hw => hw.mono fun _ _ e => congrArg (fun y : values f => y.val) e)

section
omit [Fintype H]
variable {P Q : Formal H → Prop}

lemma labels (k : H → Labels n) : Enforce n (fun w => w.Valid k) :=
  ⟨k,fun _ h => h⟩

lemma Enforce.mono (hp : Enforce n P) (hl : n ≤ l) : Enforce l P := by
  obtain ⟨k,hk⟩ := hp
  exact encode (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hl) k _ hk

lemma Enforce.and (hp : Enforce n P) (hq : Enforce m Q) :
    Enforce (n+m) (fun w => P w ∧ Q w) := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨j,hj⟩ := hq
  refine encode ?_ (fun x => (k x,j x)) _ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_add]
  · intro w hw
    exact ⟨hk w (hw.mono fun _ _ e => (Prod.mk.inj e).1),
      hj w (hw.mono fun _ _ e => (Prod.mk.inj e).2)⟩

lemma together {R : Fin m → Formal H → Prop} (h : ∀ i, Enforce n (R i)) :
    Enforce (n*m) (fun w => ∀ i, R i w) := by
  unfold Enforce at h
  choose k hk using h
  refine encode ?_ (fun x i => k i x) _ ?_
  · simp only [Fintype.card_fun,Labels,Fintype.card_fin,pow_mul]
    exact le_rfl
  · intro w hw i
    exact hk i w (hw.mono fun _ _ e => congrFun e i)
end

#print axioms together
end Cyclic.Orders.NearFour.Three
end
