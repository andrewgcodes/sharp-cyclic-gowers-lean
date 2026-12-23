import OrdersPartnersAlphabetNet

noncomputable section
namespace Cyclic.Orders.Agreement.Alphabet
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise
open Coefficients Denom.Exact Counting
open Cube (defect values pr)
variable {X H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {t n m a b d r j k c : ℕ} {B : Balls V} {A D : Finset V} {P : Fin d → V}

lemma factors {Y : Type} {f : X → V} (C : Finset Y) (c : X → Y)
    (hc : ∀ x, c x ∈ C) (h : ∀ x y, c x = c y → Fits B t b P (f x-f y))
    (hj : C.card ≤ j) [Nonempty X] : Tags j (Fits B t b P) f := by
  have hrep (y : Y) : ∃ x, y ∈ Set.range c → c x = y := by
    by_cases he : y ∈ Set.range c
    · obtain ⟨x,rfl⟩ := he
      exact ⟨x,fun _ => rfl⟩
    exact ⟨Classical.arbitrary X,fun h' => (he h').elim⟩
  choose v hv using hrep
  exact ⟨C.image (fun y => f (v y)),card_image_le.trans hj,
    fun x => ⟨_,mem_image_of_mem _ (hc x),h _ _ (hv _ (Set.mem_range_self x)).symm⟩⟩

lemma Fits.diff {x y z : V} (hx : Fits B t a P (x-z)) (hy : Fits B t a P (y-z)) :
    Fits B t ((a+1)*2) P (x-y) :=
  fits_large ((combined B (a*t) a P).join hx.small ((combined B (a*t) a P).symm hy.small))

lemma three_tags [Nonempty X] {F G L : X → V} {U W Y : Fin m → V}
    (hD : D.card ≤ j)
    (hF : Tags j (Fits B t m U) F) (hG : Tags j (Fits B t m W) G)
    (hL : Tags j (Fits B t m Y) L)
    (h : ∀ x, ∃ z ∈ D, B.near t (F x + G x - L x - z))
    (hnet : ∀ x y z : V, Fits B t ((m+1)*2) U x → Fits B t ((m+1)*2) W y →
      Fits B t ((m+1)*2) Y z → B.near ((m+1)*2*t) (x+y+z) → Fits B t b P x) :
    Tags (j^4) (Fits B t b P) F := by
  obtain ⟨S,hS,hs⟩ := hF
  obtain ⟨T,hT,ht⟩ := hG
  obtain ⟨A,hA,ha⟩ := hL
  choose s hsm hfs using hs
  choose u hum hgu using ht
  choose v hvm hlv using ha
  choose w hwm hw using h
  let c := fun x => (s x,u x,v x,w x)
  refine factors (S ×ˢ T ×ˢ A ×ˢ D) c (fun x => mem_product.mpr ⟨hsm x,
    mem_product.mpr ⟨hum x,mem_product.mpr ⟨hvm x,hwm x⟩⟩⟩) ?_ ?_
  · intro x y he
    simp only [c,Prod.mk.injEq] at he
    obtain ⟨es,eu,ev,ew⟩ := he
    have h₁ := hfs x
    have h₂ := hgu x
    have h₃ := hlv x
    have h₄ := hw x
    rw [es] at h₁
    rw [eu] at h₂
    rw [ev] at h₃
    rw [ew] at h₄
    refine hnet _ _ _ (h₁.diff (hfs y)) (h₂.diff (hgu y)) ((hlv y).diff h₃) ?_
    refine B.mono (show t+t ≤ (m+1)*2*t by rw [← two_mul, mul_assoc]; nlinarith) ?_
    convert B.minus h₄ (hw y) using 1
    abel
  simp only [card_product]
  exact (Nat.mul_le_mul hS (Nat.mul_le_mul hT (Nat.mul_le_mul hA hD))).trans_eq (by ring)

lemma extend_tags {F G L : X → V} (hb : 1 ≤ b)
    (hF : Tags (j^4) (Fits B t b P) F) (hG : Tags (j^4) (Fits B t b P) G)
    (hD : D.card ≤ j) (h : ∀ x, ∃ z ∈ D, B.near t (F x + G x - L x - z)) :
    Tags (j^9) (Fits B t ((b+1)*3) P) L := by
  obtain ⟨S,hS,hs⟩ := hF
  obtain ⟨T,hT,ht⟩ := hG
  refine ⟨S+T-D,card_sub_le.trans ((Nat.mul_le_mul (card_add_le.trans
    (Nat.mul_le_mul hS hT)) hD).trans_eq (by ring)),?_⟩
  intro x
  obtain ⟨u,hu,h₁⟩ := hs x
  obtain ⟨v,hv,h₂⟩ := ht x
  obtain ⟨z,hz,h₃⟩ := h x
  refine ⟨_,sub_mem_sub (add_mem_add hu hv) hz,?_⟩
  let M := combined B (b*t) b P
  apply fits_large
  convert M.minus (M.triangle h₁.small h₂.small) (fits_near h₃ hb P).small using 1
  abel

def rowsize (m : ℕ) := (total ((m+1)*2)+1)*3

lemma growth_row {l : ℕ → ℕ} (h : Growth l) : Growth (fun m => rowsize (l m)) :=
  ((growth_total ((h.add (Growth.const 1)).mul (Growth.const 2))).add (Growth.const 1)).mul
    (Growth.const 3)

theorem rows [Module ℚ V] [Nonempty X] (hB : Short.Lift.Stable B)
    (ha : A.card ≤ 2^m) (hd : D.card ≤ j) (F : H → X → V)
    (hs : ∀ x, Covered B t m j A (F x))
    (h : ∀ x y z, ∃ v ∈ D, B.near t (F x z+F y z-F (x+y) z-v)) :
    ∃ d ≤ rowsize m, ∃ P : Fin d → V, (∀ i, P i ∈ A) ∧
      ∀ x, Tags (j^9) (Fits B t (rowsize m) P) (F x) := by
  unfold Covered at hs
  choose U hu ht using hs
  let b := (m+1)*2
  have hmb : m ≤ b := by unfold b; omega
  obtain ⟨d,P,E,hle,hp,hE,he⟩ := triads (t := t) B hB (by unfold b; omega : 2 ≤ b) hmb
    (ha.trans (Nat.pow_le_pow_right (by decide) hmb)) U hu
  have hgood (x w : H) (hx : ¬E (x,w)) : Tags (j^4) (Fits B t (total b) P) (F x) :=
    three_tags hd (ht x) (ht w) (ht (x+w)) (h _ _) (he _ _ hx)
  refine ⟨d,hle.trans (by change total b ≤ (total b+1)*3; omega),P,hp,?_⟩
  intro x
  obtain ⟨y,z,rfl,⟨w,hw⟩,⟨w',hw'⟩⟩ := split_pairs E hE x
  exact extend_tags (by unfold total; omega) (hgood y w hw) (hgood z w' hw') hd (h _ _)

#print axioms rows

end Cyclic.Orders.Agreement.Alphabet
end
