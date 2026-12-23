import OrdersReturnNearFourDefs
import OrdersReturnMixed
import OrdersOrderedNearFourBasic

/-! Part I. Extend the sparse table by the full ordered extension
theorem on two axes. Defect prototypes are joint regular functions. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}


lemma values_from [Fintype X] [Fintype Y] {f : X → V} (g : Y → V)
    (h : ∀ x, ∃ y, f x = g y) : (Cube.values f).card ≤ Fintype.card Y := by
  have hs : Cube.values f ⊆ univ.image g := by
    apply image_subset_iff.mpr
    intro x _
    obtain ⟨y,hy⟩ := h x
    exact mem_image.mpr ⟨y,mem_univ _,hy.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_univ))

lemma encode [Fintype X] (f : X → V) (h : (Cube.values f).card ≤ 2^n) :
    ∃ g : X → Fin (2^n), ∀ x y, g x = g y → f x = f y := by
  have hc : Fintype.card (↥(Cube.values f)) ≤ Fintype.card (Fin (2^n)) := by
    rw [Fintype.card_coe,Fintype.card_fin]; exact h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun x => i ⟨_,Cube.value_mem f x⟩,fun _ _ he => congrArg Subtype.val (i.injective he)⟩

lemma encode_type [Fintype Y] (f : X → Y) (h : Fintype.card Y ≤ 2^n) :
    ∃ g : X → Fin (2^n), ∀ x y, g x = g y → f x = f y := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Y ≤ Fintype.card (Fin (2^n)) from h.trans_eq (Fintype.card_fin _).symm)
  exact ⟨i ∘ f,fun _ _ he => i.injective he⟩

lemma reg_mono [AddCommGroup H] [Fintype H] [AddCommGroup V] {f : H → V}
    (hf : Regular n f) (h : n ≤ l) : Regular l f :=
  (show (Cube.values (defect f)).card ≤ 2^n from hf).trans (Nat.pow_le_pow_right (by decide) h)

lemma unary [AddCommGroup H] [Fintype H] {F : Ordered.Row 1 H ℝ} (h : Ordered.A 1 n F) :
    Regular n (fun x => F (Fin.cons x Fin.elim0)) := by
  obtain ⟨_,P,_,hp⟩ := Ordered.A_succ.mp h
  apply GraphLift.ordered_regular.mpr
  refine ⟨fun i => P i Fin.elim0,fun a b => ?_⟩
  obtain ⟨i,hi⟩ := hp a b
  exact ⟨i,sub_eq_zero.mp (Ordered.D_zero.mp hi)⟩

lemma small [Fintype H] {F : Ordered.Row 1 H ℝ} (h : Ordered.D 1 n F) :
    (Cube.values (fun x => F (Fin.cons x Fin.elim0))).card ≤ 2^n := by
  obtain ⟨P,hp⟩ := Ordered.D_succ.mp h
  apply le_trans _ (Fintype.card_fin (2^n)).le
  apply values_from (fun i => P i Fin.elim0)
  intro x
  obtain ⟨i,hi⟩ := hp x
  exact ⟨i,sub_eq_zero.mp (Ordered.D_zero.mp hi)⟩

def axes (H : Type) : H × H ≃ (Fin 2 → H) :=
  ⟨fun y => Fin.cons y.1 (Fin.cons y.2 Fin.elim0),fun v => (v 0,v 1),
    fun _ => rfl,fun v => by
      funext i
      fin_cases i <;> rfl⟩

lemma split_axes [AddCommGroup H] {D : H × H → Prop} {f : H → H → ℝ}
    (h : Separate D f) : Return.Separate (D ∘ (axes H).symm)
      (Function.uncurry f ∘ (axes H).symm) := by
  intro i e he a b c d ha hb hc hd hab
  change D (e a 0,e a 1) at ha
  change D (e b 0,e b 1) at hb
  change D (e c 0,e c 1) at hc
  change D (e d 0,e d 1) at hd
  change f (e a 0) (e a 1) + f (e b 0) (e b 1) = f (e c 0) (e c 1) + f (e d 0) (e d 1)
  fin_cases i
  · have h0 : ∀ t, e t 0 = t := he.1
    have h1 : ∀ t, e t 1 = e 0 1 := he.2 1 (by decide)
    simp only [h0,h1] at ha hb hc hd ⊢
    exact h.2 _ _ _ _ _ ha hb hc hd hab
  · have h0 : ∀ t, e t 0 = e 0 0 := he.2 0 (by decide)
    have h1 : ∀ t, e t 1 = t := he.1
    simp only [h0,h1] at ha hb hc hd ⊢
    exact h.1 _ _ _ _ _ ha hb hc hd hab

lemma palette [NeZero p] {G : Ordered.Row 2 (ZMod p) ℝ} (h : Ordered.A 2 n G) :
    Nonempty (Palette n (fun a x => G (axes _ (a,x)))) := by
  obtain ⟨hf,P,hP,hq⟩ := Ordered.A_succ.mp h
  choose i hi using hq
  exact ⟨⟨fun a => unary (hf a),fun j x => P j (Fin.cons x Fin.elim0),
    fun j => unary (hP j),i,fun a b => small (hi a b)⟩⟩

theorem initial : ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [NeZero p], 2 ≤ n →
    ∀ (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ),
      eps n ≤ pr D → Separate D q → ∃ F, Nonempty (Palette (C*n) F) ∧
        eps (C*n) ≤ pr (fun y => D y ∧ F y.1 y.2 = q y.1 y.2) := by
  obtain ⟨c,hc,h⟩ := Return.fits 2
  refine ⟨c,hc,?_⟩
  intro n p _ hn D q hp hq
  obtain ⟨G,hG,hd⟩ := h hn _ _ (hp.trans_eq (Completion.iso (axes _).symm D).symm)
    ((split_axes hq).lines _)
  refine ⟨_,palette hG,?_⟩
  exact hd.trans_eq (Completion.iso (axes _) (fun x => D ((axes _).symm x) ∧
    G x = Function.uncurry q ((axes _).symm x))).symm

theorem private_rows (h : TaggedLifts) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [Fact (Nat.Prime p)], 2 ≤ n →
      ∀ {F : ZMod p → ZMod p → ℝ}, Palette (A*n) F → Nonempty (Private (C*n) F) := by
  obtain ⟨C,hC,ht⟩ := h A ha
  refine ⟨C,hC,?_⟩
  intro n p _ hn F R
  have hs (a) : ∃ (Z : ZMod p → Vec (C*n)) (U : Vec (C*n) →ₗ[ℝ] ℝ) (v : ZMod p → ℝ),
      Lifts (C*n) Z ∧ (Cube.values v).card ≤ 2^(C*n) ∧ ∀ x,F a x = U (Z x) + v x := by
    obtain ⟨r,Z,U,v,hZ,hv,he⟩ := ht _ hn (F a) (R.reg a)
    obtain ⟨Y,hY,π,hπ⟩ := hZ.pad hZ.size le_rfl
    exact ⟨Y,U.comp π,v,hY,hv,fun x => by rw [LinearMap.comp_apply,hπ]; exact he _⟩
  choose Z U v hZ hv he using hs
  exact ⟨⟨Z,U,v,hZ,hv,he⟩⟩

#print axioms initial
#print axioms private_rows
end PairProof
end Cyclic.Orders.NearFour
end
