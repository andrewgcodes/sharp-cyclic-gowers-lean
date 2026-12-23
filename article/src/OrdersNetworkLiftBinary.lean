import OrdersNetworkUses
import ShortLift

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Cube Short Short.Lift
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {n j a b m d Q p e t : ℕ}

namespace LinearLift

variable {B : Balls V} {D : Finset V} {x y : V} {f : H → V}

def Near (B : Balls V) (D : Finset V) (n : ℕ) (x : V) :=
  ∃ z, Uses n D z ∧ B.near n (x-z)

def Defects (B : Balls V) (D : Finset V) (f : H → V) :=
  ∀ x y, ∃ z ∈ D, B.near 1 (defect f x y - z)

lemma scaled (hB : Stable B) (t : ℕ) : Stable (B.scaled t) :=
  fun q _ _ h => hB q h

omit [Module ℚ V] in
lemma rescale (hf : ∀ x y, ∃ z ∈ D, B.near t (defect f x y - z)) :
    Defects (B.scaled t) D f := by
  intro x y
  obtain ⟨z,hz,h⟩ := hf x y
  exact ⟨z,hz,show B.near (t*1) _ from by rw [mul_one]; exact h⟩

omit [Module ℚ V] in
lemma Near.mono (h : Near B D m x) (hl : m ≤ n) : Near B D n x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz.mono hl,B.mono hl he⟩

omit [Module ℚ V] in
lemma Near.neg (h : Near B D m x) : Near B D m (-x) := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨-z,hz.neg,by rw [neg_sub_neg];exact B.symm he⟩

omit [Module ℚ V] in
lemma Near.add (h : Near B D m x) (g : Near B D n y) : Near B D (m+n+1) (x+y) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨w,hw,hf⟩ := g
  exact ⟨v+w,hv.add hw,by rw [add_sub_add_comm];exact B.mono (Nat.le_succ _) (B.triangle he hf)⟩

omit [Module ℚ V] in
lemma Near.sub (h : Near B D m x) (g : Near B D n y) : Near B D (m+n+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Near.dbl (h : Near B D m x) (hs : Stable B) : Near B D (m+1) (x+x) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z+z,?_,?_⟩
  · simpa only [two_smul ℕ] using hz.nsmul (a:=2) (n:=1) le_rfl
  rw [add_sub_add_comm,← two_smul ℚ]
  exact B.mono (Nat.le_succ _) (hs _ he)

lemma Near.divide (h : Near B D m x) (hs : Stable B) (ha : 0 < a) (hb : a ≤ 2^j) :
    Near B D (m+j) ((a:ℚ)⁻¹ • x) := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨_,hz.div ha hb,by rw [← smul_sub]; exact B.mono (Nat.le_add_right m j) (hs _ he)⟩

omit [Module ℚ V] in
lemma Defects.one (h : Defects B D f) (x y : H) : Near B D 1 (defect f x y) := by
  obtain ⟨z,hz,he⟩ := h x y
  exact ⟨z,Uses.mem hz,he⟩

omit [Module ℚ V] in
lemma Defects.zero (h : Defects B D f) : Near B D 1 (f 0) := by
  simpa [defect] using h.one 0 0

lemma Defects.binary (h : Defects B D f) (hs : Stable B) (ha : a < 2^j) (x : H) :
    Near B D (5*j+1) (a • f x - f (a • x)) := by
  induction j generalizing a with
  | zero =>
    have h0 : a = 0 := by rw [pow_zero] at ha;omega
    simpa [h0] using h.zero.neg
  | succ j ih =>
    rw [pow_succ] at ha
    let b := a/2
    have hb := ih (a:=b) (by unfold b;omega)
    have hu : Near B D (5*j+4) ((b+b) • f x - f ((b+b) • x)) := by
      have he := (hb.dbl hs).add (h.one (b • x) (b • x))
      convert he using 1
      rw [add_smul,add_smul,defect];abel
    rcases (show a = b+b ∨ a = b+b+1 by unfold b;omega) with h'|h'
    · rw [h'];exact hu.mono (by omega)
    · rw [h']
      convert hu.add (h.one ((b+b) • x) x) using 1
      · omega
      · rw [add_smul,one_smul,add_smul (b+b) 1 x,one_smul,defect];abel

end LinearLift

theorem binary (B : Balls V) (hB : Stable B) (D : Finset V) (f : H → V) {t j a : ℕ}
    (hf : ∀ x y, ∃ z ∈ D, B.near t (defect f x y - z)) (ha : a < 2^j) (x : H) :
    ∃ z, Uses (5*j+1) D z ∧ B.near ((5*j+1)*t) (a • f x - f (a • x) - z) := by
  rw [Nat.mul_comm _ t]
  exact (LinearLift.rescale hf).binary (LinearLift.scaled hB t) ha x

#print axioms binary

end Cyclic.Orders.Agreement
end
