import DescentReadout

/-!
# Descent to the prime period (§12.2)

The entire fixed section has a degree-two model of height one.
Taking a section therefore retains the agreement estimate, with a
loss of at most four in the exponent controlling the dimension.
-/
noncomputable section
namespace Cyclic.Descent
open Counting Cube Coord
open Partners.Strip (H)
set_option autoImplicit false

variable {m m' l l' n p j : ℕ}

lemma Realization.mono {U : Type} [AddCommGroup U] {f : U → ℝ}
    (h : Realization m f) (hm : m ≤ m') : Realization m' f := by
  obtain ⟨d,hd,G,hw,hp,r,hr,hb,L,hL⟩ := h
  exact ⟨d,hd.trans hm,G,hw,hp,r,hr,
    fun x => (hb x).trans (pow_le_pow_right₀ (by norm_num) hm),L,hL⟩

lemma expense (hn : 2 ≤ n) (hj : j ≤ n) (C : ℕ) :
    n^C * (4*j+6) ≤ n^(C+4) := by
  rw [pow_add]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 8*n := by omega
    _ = 2^3*n := by norm_num
    _ ≤ n^3*n := by gcongr
    _ = n^4 := by rw [← pow_succ]

variable [NeZero p] {A : H p j → Prop} {f : H p j → ℝ}

lemma Output.mono (h : Output l m A f) (hl : l ≤ l') (hm : m ≤ m') : Output l' m' A f := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg.mono hm,(div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hl)).trans he⟩

theorem of_fixed (h : Denom.Return.Fixed l m A f) : Output l (m*(4*j+6)) A f := by
  obtain ⟨w,g,hg,he⟩ := h
  exact ⟨_,realize w hg,he⟩

theorem statement (h : Denom.Return.FixedStatement) : Statement := by
  obtain ⟨C,T,h⟩ := h
  refine ⟨C+4,T,?_⟩
  intro n p j _ hn hj hp ht A f he
  exact (of_fixed (h hn hp ht A f he)).mono
    (Nat.mul_le_mul_left _ (Nat.le_add_right C 4)) (expense hn hj C)

#print axioms realize
#print axioms of_fixed
#print axioms statement

end Cyclic.Descent
