import OrdersFibreRow
import OrdersPartnersAlphabetDefs

/-! Dilate a single axis in a partially additive array. Binary addition
keeps the approximating array small enough for the bounded-alphabet
theorem. Its defect tags are indexed by just two original tags. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

open Cube (defect values)
variable {r i : ℕ}

def line (F : (Fin r → H) → V) (j : Fin r) (x : Fin r → H) (u : H) :=
  F (Function.update x j u)

def Partial (B : Balls V) (D : Finset V) (F : (Fin r → H) → V) :=
  ∀ (j : Fin r) x a b, ∃ z ∈ D, B.near 1 (defect (line F j x) a b - z)

def stretch (m : ℕ) (h : Fin r) (x : Fin r → H) :=
  Function.update x h (m • x h)

def dilate (m : ℕ) (h : Fin r) (F : (Fin r → H) → V) (x : Fin r → H) :=
  m • F x - F (stretch m h x)

omit [Module ℚ V] in
lemma line_dilate (m : ℕ) (h : Fin r) (F : (Fin r → H) → V) (x : Fin r → H) (u : H) :
    line (dilate m h F) h x u = dil m (line F h x) u := by
  simp [line,dilate,stretch,dil]

lemma dilate_approx (hB : Short.Lift.Stable B) (hm : m < 2^i)
    (h : Fin r) {F : (Fin r → H) → V} (hf : Partial B D F) (x : Fin r → H) :
    ∃ z, Uses (5*i+1) D z ∧ B.near (5*i+1) (dilate m h F x - z) := by
  obtain ⟨z,hz,he⟩ := binary B hB D (line F h x) (hf h x) hm (x h)
  refine ⟨z,hz,?_⟩
  simpa only [mul_one,line,Function.update_eq_self,dilate,stretch] using he

def dilTags (m : ℕ) (D : Finset V) :=
  (D ×ˢ D).image (fun z => m • z.1 - z.2)

omit [Module ℚ V] in
lemma dilTags_size (m : ℕ) (hD : D.card ≤ 2^n) : (dilTags m D).card ≤ 2^(n+n) := by
  rw [pow_add]
  exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hD hD)

omit [Module ℚ V] in
lemma dilTags_use (hm : m < 2^i) {v : V} (hv : v ∈ dilTags m D) : Uses (i+3) D v := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact (((Uses.mem hx).nsmul hm.le).sub (Uses.mem hy)).mono (by omega)

omit [Module ℚ V] in
lemma stretch_line (m : ℕ) (h j : Fin r) (x : Fin r → H) (a : H) :
    stretch m h (Function.update x j a) =
      Function.update (stretch m h x) j (if j = h then m • a else a) := by
  by_cases e : j = h
  · subst j; simp [stretch]
  simp only [stretch,Function.update_of_ne (Ne.symm e),if_neg e]
  exact Function.update_comm e _ _ _

lemma dilate_defect (hB : Short.Lift.Stable B) (m : ℕ) (h : Fin r)
    {F : (Fin r → H) → V} (hf : Partial B D F) (j : Fin r) (x : Fin r → H) (a b : H) :
    ∃ z ∈ dilTags m D, B.near 2 (defect (line (dilate m h F) j x) a b - z) := by
  let u := fun a : H => if j = h then m • a else a
  have hu : u (a+b) = u a + u b := by
    by_cases hj : j = h <;> simp [u,hj,smul_add]
  obtain ⟨z,hz,he⟩ := hf j x a b
  obtain ⟨w,hw,he'⟩ := hf j (stretch m h x) (u a) (u b)
  refine ⟨_,mem_image.mpr ⟨(z,w),mem_product.mpr ⟨hz,hw⟩,rfl⟩,?_⟩
  have hi := B.minus (stable_nat hB m he) he'
  convert hi using 1
  unfold defect
  rw [← hu]
  simp only [line,dilate,stretch_line,u,smul_sub,smul_add]
  abel

def dilRadius (i : ℕ) := (5*i+1)+(5*i+1)+(5*i+1)+2

lemma approx_defect (hB : Short.Lift.Stable B) (m : ℕ) (h : Fin r)
    {F Y : (Fin r → H) → V} (hf : Partial B D F)
    (hy : ∀ x, B.near (5*i+1) (dilate m h F x - Y x))
    (j : Fin r) (x : Fin r → H) (a b : H) :
    ∃ z ∈ dilTags m D, B.near (dilRadius i) (defect (line Y j x) a b - z) := by
  obtain ⟨z,hz,he⟩ := dilate_defect hB m h hf j x a b
  refine ⟨z,hz,B.join (y := defect (line (dilate m h F) j x) a b) ?_ he⟩
  apply B.symm
  rw [defect,defect,sub_sub_sub_comm,add_sub_add_comm]
  exact B.minus (B.triangle (hy _) (hy _)) (hy _)

def coverWidth (i n : ℕ) := ((n+n+(5*i+3))+1)^17 + (n+n)
def coverBits (i n k : ℕ) := k*(n+n+(5*i+3)+k+1)+k
def coverCost (i k : ℕ) := 5*i+1+k*dilRadius i

variable [Fintype H]
def Cover (B : Balls V) (D : Finset V) (F : (Fin r → H) → V) (h : Fin r)
    (m i n k c : ℕ) :=
  ∃ (P : Fin k → V) (v : (Fin r → H) → V),
    (∀ j, Uses (coverBits i n k) D (P j)) ∧ cnt v ≤ c ∧
    ∀ x, Thick B (coverCost i k) (RBox k P) (dilate m h F x - v x)

theorem prepare (hba : BoundedAlphabet r) :
    ∃ C : ℕ, ∀ {n i m : ℕ}, 2 ≤ n → m < 2^i →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (B : Balls V), Short.Lift.Stable B → ∀ (D : Finset V), D.card ≤ 2^n →
      ∀ (F : (Fin r → H) → V), Partial B D F → ∀ h : Fin r,
        Cover B D F h m i n ((coverWidth i n)^C) (2^(C*(n+n))) := by
  obtain ⟨C,_,hc⟩ := hba
  refine ⟨C,?_⟩
  intro n i m hn hm H V _ _ _ _ B hB D hD F hf h
  choose Y hu hy using dilate_approx hB hm h hf
  have ht : n ≤ n+n+(5*i+3) := by omega
  obtain ⟨S,hS,hs⟩ := Uses.alphabet (hn.trans ht)
    (hD.trans (Nat.pow_le_pow_right (by decide) ht))
  have hY : cnt Y ≤ 2^(coverWidth i n) := by
    apply (card_values Y S (fun x => hs _ ((hu x).mono (by omega)))).trans
    exact hS.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hw : n+n ≤ coverWidth i n := Nat.le_add_left _ _
  obtain ⟨P,v,hP,hv,_,he⟩ := hc (by omega : 2 ≤ n+n) hw B hB (dilTags m D)
    (dilTags_size m hD) Y hY (approx_defect hB m h hf hy)
  refine ⟨P,v,fun j => (hP j).bind ?_,hv,fun x => ?_⟩
  · intro z hz
    rcases mem_union.mp hz with h₁|h₂
    · obtain ⟨x,rfl⟩ := exists_value h₁
      exact (hu x).mono (by omega)
    · exact (dilTags_use hm h₂).mono (by omega)
  · obtain ⟨y,hy',hv'⟩ := he x
    refine ⟨y,hy',B.join (y := Y x - v x) ?_ hv'⟩
    rw [sub_sub_sub_cancel_right]
    exact hy x

#print axioms prepare
end Coarse
end Cyclic.Orders.Agreement
end
