import NetworkDilationSplit

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable [Module ℚ V] {b l a c : ℕ}
variable {X : Type} [Fintype X]

lemma cnt_of_equal {Y Z : Type} {f : X → Y} {g : X → Z} (h : ∀ x y, g x = g y → f x = f y) :
    cnt f ≤ cnt g := by
  have hr (z : ↥(values g)) := exists_value z.property
  choose r hr using hr
  have he : values f ⊆ univ.image (fun z => f (r z)) := by
    intro v hv
    obtain ⟨x,rfl⟩ := exists_value hv
    exact mem_image.mpr ⟨⟨g x,Cube.value_mem _ _⟩,mem_univ _,h _ _ (hr _)⟩
  exact (card_le_card he).trans (card_image_le.trans_eq (by rw [card_univ,Fintype.card_coe]))

def rowWidth (m b : ℕ) := (m*b+b)+(m*b+b)
def rowDet (d m b : ℕ) := Short.height d (rowWidth m b)
def rowCarry (d m b : ℕ) := d * (Short.bound d (rowWidth m b) * b)
def rowTransfer (d m b l : ℕ) := d * (d * (rowDet d m b * (l+l)) * b)
def rowCells (a c : ℕ) := a*a*c
def rowRange (d k m b l a : ℕ) :=
  ((2 * rowCarry d m b + 1)^d * a) * (2 * (rowTransfer d m b l + rowDet d m b) + 1)^k

omit [Module ℚ V] [AddCommGroup V] [AddCommGroup H] in
lemma precompose (f : H → V) (g : H → H) (hf : cnt f ≤ a) :
    cnt (fun x => f (g x)) ≤ a := (cnt_pre g f).trans hf

def dil (m : ℕ) (f : H → G) (y : H) := m • f y - f (m • y)

omit [Fintype H] in
lemma dil_integral {z : H → Q d} {χ : H →+ Tor d}
    (h : ∀ x, res d (z x) = χ x) (m : ℕ) (x : H) : Integral (dil m z x) := by
  rw [Integral,dil,map_sub,map_nsmul,h,h,map_nsmul,sub_self]

omit [Fintype H] in
lemma dil_bound {z : H → Q d} (hz : ∀ x, Bound b (z x)) (m : ℕ) (x : H) :
    Bound ((m*b+b:ℕ):ℚ) (dil m z x) := by
  push_cast
  exact ((hz x).scale m).sub (hz _)

lemma split_cells (z : H → Q d) (A : Read d V) (χ : H →+ Tor d)
    (P : Read k V) (v : H → Vec k) (t u : H → V)
    (hz : ∀ x, Bound b (z x)) (hr : ∀ x, res d (z x) = χ x)
    (hv : ∀ x, Small l (v x)) (ht : cnt t ≤ a) (hu : cnt u ≤ c)
    (he : ∀ x, A (dil m z x) + dil m t x = P (rat (v x)) + u x) :
    ∃ (D : ℕ) (Q : IMat d d) (M : IMat k d), 0 < D ∧ D ≤ rowDet d m b ∧
      (∀ x, Bound (rowCarry d m b) (mapQ Q (z x))) ∧
      (∀ x, Bound (rowTransfer d m b l) (mapQ M (z x))) ∧
      cnt (fun x => mapQ Q (dil m z x)) ≤ rowCells a c ∧
      ∀ x, D • A (z x) = A (mapQ Q (z x)) + P (mapQ M (z x)) := by
  let tag := fun x => (dil m t x, u x)
  have ht' : cnt (dil m t) ≤ a*a :=
    cnt_sub (cnt_map (fun y => m • y) ht) (precompose t (fun x => m • x) ht)
  have htag : cnt tag ≤ rowCells a c := (pair_values _ _).trans (Nat.mul_le_mul ht' hu)
  let I := {p : H×H // tag p.1 = tag p.2}
  have hw (i : I) : ∃ w : Vec d, dil m z i.val.1 - dil m z i.val.2 = rat w :=
    integral_vec (by rw [Integral,map_sub,(dil_integral hr m i.val.1 : res d _ = 0),
      (dil_integral hr m i.val.2 : res d _ = 0),sub_self])
  choose w hw' using hw
  have hw'' (i : I) : Small (rowWidth m b) (w i) := by
    rw [← bound_rat_iff,← hw',rowWidth,Nat.cast_add]
    exact (dil_bound hz m _).sub (dil_bound hz m _)
  let g := fun i : I => (v i.val.1 - v i.val.2)
  have hg (i : I) : Small (l+l) (g i) := fun j =>
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hv _ j) (hv _ j))
  have h (i : I) : A (rat (w i)) = P (rat (g i)) := by
    have eg : rat (g i) = rat (v i.val.1) - rat (v i.val.2) := by
      funext j
      simp only [g,rat,Pi.sub_apply,Int.cast_sub]
    rw [← hw',eg,map_sub,map_sub]
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj i.property
    have e₃ := he i.val.1
    rw [e₁,e₂] at e₃
    simpa only [add_sub_add_right_eq_sub] using congrArg₂ (· - ·) e₃ (he i.val.2)
  obtain ⟨D,Q,M,hD,hD',hQ,hM,hw₀,hrow⟩ := split_readout g A P hw'' hg h
  refine ⟨D,Q,M,hD,hD',?_,?_,?_,fun x => hrow (z x)⟩
  · intro x
    unfold rowCarry
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mapQ_bound hQ (hz _)
  · intro x
    unfold rowTransfer rowDet
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mapQ_bound hM (hz _)
  · apply le_trans _ htag
    apply cnt_of_equal
    intro x y hxy
    rw [← sub_eq_zero,← map_sub,hw' (⟨(x,y),hxy⟩ : I)]
    exact hw₀ _


theorem good_row (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hm : 2*rowCells a c ≤ m) (hpos : 0 < rowCells a c)
    (hdet : rowDet d m b < p) (hlarge : (rowCells a c)^iterations (rowCarry d m b) < p)
    (F : H → V) (z : H → Q d) (A : Read d V) (χ : H →+ Tor d)
    (P : Read k V) (v : H → Vec k) (t u : H → V)
    (hz : ∀ x, Bound b (z x)) (hr : ∀ x, res d (z x) = χ x)
    (hv : ∀ x, Small l (v x)) (ht : cnt t ≤ a) (hu : cnt u ≤ c)
    (hF : ∀ x, F x = A (z x) + t x)
    (hd : ∀ x, dil m F x = P (rat (v x)) + u x) :
    ∃ β : H →+ Tor k, cnt (fun x => F x - P (rep (β x))) ≤ rowRange d k m b l a := by
  have he (x : H) : A (dil m z x) + dil m t x = P (rat (v x)) + u x := by
    rw [← hd]
    simp only [dil,hF,map_sub,map_nsmul,smul_add]
    abel
  obtain ⟨D,Q,M,hD,hD',hQ,hM,htg,hrow⟩ := split_cells z A χ P v t u hz hr hv ht hu he
  have h₁ (Z : IMat k d) (x : H) : res k (mapQ Z (z x)) = (mapT Z).comp χ x := by
    rw [res_mapQ,hr,AddMonoidHom.comp_apply]
  have h₂ (x : H) : res d (mapQ Q (z x)) = (mapT Q).comp χ x := by
    rw [res_mapQ,hr,AddMonoidHom.comp_apply]
  have hs : (mapT Q).comp χ = 0 := by
    apply dilation_obstruction hp hann hpos hm hlarge (fun x => mapQ Q (z x))
      (fun y => m • y) h₂ hQ
    simpa only [dil,map_sub,map_nsmul] using htg
  have hi := integral_count (fun x => mapQ Q (z x))
    (fun x => (h₂ x).trans (DFunLike.congr_fun hs x)) hQ
  have hf : cnt (fun x => D • F x - P (mapQ M (z x))) ≤ (2*rowCarry d m b+1)^d*a := by
    have hu' := cnt_add (cnt_map A hi) (cnt_map (fun v => D • v) ht)
    simpa only [hF,smul_add,hrow,add_right_comm (A _) (P _),add_sub_cancel_right] using hu'
  obtain ⟨β,hβ⟩ := round_readout hp hann hD (hD'.trans_lt hdet) _ _ P F (h₁ M) hM hf
  refine ⟨β,hβ.trans ?_⟩
  unfold rowRange
  gcongr

#print axioms split_cells
#print axioms good_row

end Cyclic.Network.Dilation
end
