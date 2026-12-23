import OrdersFibreExactFourCenter

/-! Multiplication by one positive trigonometric factor is a three-term
positive average of frequency shifts. No independence of the entries
in the list is needed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}
namespace ProductKernel
variable [NeZero p] {U : Fin d → ZMod p} {m n b : ℕ}


def factor (a y : ZMod p) : ℝ := (2+(chi a y).re)/3

def base (U : Fin d → ZMod p) (x : ZMod p) := ∏ i, factor (U i) x

def raw (U : Fin d → ZMod p) (b : ℕ) (x : ZMod p) := base U x ^ b

def ft (f : ZMod p → ℝ) (ξ : ZMod p) : ℂ := 𝔼 x, (f x:ℂ) * chi ξ x

def support (U : Fin d → ZMod p) (m : ℕ) (ξ : ZMod p) :=
  ∃ c : Fin d → ℤ, (∀ i, (c i).natAbs ≤ m) ∧ ξ = ∑ i, c i • U i

structure Good (U : Fin d → ZMod p) (m : ℕ) (f : ZMod p → ℝ) : Prop where
  positive : ∀ ξ, ∃ a : ℝ, 0 ≤ a ∧ ft f ξ = a
  box : ∀ ξ, ft f ξ ≠ 0 → support U m ξ

omit [NeZero p] in
lemma support.neg {ξ : ZMod p} (h : support U m ξ) : support U m (-ξ) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨-c,fun i => by simpa using hc i,by simp [sum_neg_distrib]⟩

omit [NeZero p] in
lemma support.move {ξ : ZMod p} (i : Fin d) (s : ℤ) (hs : s.natAbs ≤ 1)
    (h : support U m ξ) : support U (m+1) (ξ + s • U i) := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨c + Pi.single i s,?_,?_⟩
  · intro j
    rw [Pi.add_apply]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hc j) (by
      by_cases e : j = i <;> simp [e,hs]))
  · simp [Pi.single_apply,add_smul,ite_smul,sum_add_distrib]

lemma good_one (U : Fin d → ZMod p) : Good U 0 (fun _ => 1) := by
  have hh (ξ : ZMod p) : ft (fun _ => 1) ξ = if ξ = 0 then 1 else 0 := by
    simp [ft,chi_expect]
  constructor
  · intro ξ
    rw [hh]
    split <;> [exact ⟨1,zero_le_one,by simp⟩; exact ⟨0,le_rfl,by simp⟩]
  · intro ξ hξ
    have : ξ = 0 := by by_contra e; simp [hh,e] at hξ
    exact ⟨0,by simp,by simp [this]⟩

lemma shift (f : ZMod p → ℝ) (a ξ : ZMod p) :
    ft (fun x => f x * factor a x) ξ =
      (4 * ft f ξ + ft f (ξ+a) + ft f (ξ-a)) / 6 := by
  have he (x : ZMod p) : (↑(factor a x):ℂ) = (4 + chi a x + conj (chi a x))/6 := by
    rw [factor,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_ofNat,
      Complex.re_eq_add_conj]
    ring
  have hh (x : ZMod p) : chi (ξ+a) x = chi ξ x * chi a x := by
    rw [chi,add_mul,AddChar.map_add_eq_mul]; rfl
  have hd (x : ZMod p) : chi (ξ-a) x = chi ξ x * conj (chi a x) := by
    rw [sub_eq_add_neg,chi,add_mul,AddChar.map_add_eq_mul]
    exact congrArg _ (chi_neg_left a x)
  unfold ft
  rw [mul_expect,← expect_add_distrib,← expect_add_distrib,expect_div]
  refine expect_congr rfl fun x _ => ?_
  dsimp only
  rw [Complex.ofReal_mul,he,hh,hd]
  ring

variable {f : ZMod p → ℝ}

lemma Good.step (h : Good U m f) (i : Fin d) :
    Good U (m+1) (fun x => f x * factor (U i) x) := by
  constructor
  · intro ξ
    obtain ⟨a,ha,h₁⟩ := h.positive ξ
    obtain ⟨b,hb,h₂⟩ := h.positive (ξ+U i)
    obtain ⟨c,hc,h₃⟩ := h.positive (ξ-U i)
    refine ⟨(4*a+b+c)/6,by positivity,?_⟩
    rw [shift,h₁,h₂,h₃]
    push_cast
    rfl
  · intro ξ hx
    by_contra he
    have h₁ : ft f ξ = 0 := by
      by_contra hz
      exact he (by simpa using (h.box _ hz).move i 0 (by decide))
    have h₂ : ft f (ξ+U i) = 0 := by
      by_contra hz
      exact he (by simpa using (h.box _ hz).move i (-1) (by decide))
    have h₃ : ft f (ξ-U i) = 0 := by
      by_contra hz
      exact he (by simpa using (h.box _ hz).move i 1 (by decide))
    simp [shift,h₁,h₂,h₃] at hx

lemma Good.extend (h : Good U m f) (s : Finset (Fin d)) :
    Good U (m+s.card) (fun x => f x * ∏ i ∈ s, factor (U i) x) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,← Nat.add_assoc,prod_insert hi]
    simpa only [mul_assoc,mul_comm (factor (U i) _)] using ih.step i

lemma raw_good (U : Fin d → ZMod p) (b : ℕ) : Good U (b*d) (raw U b) := by
  induction b with
  | zero =>
    unfold raw
    simpa using good_one U
  | succ b ih =>
    unfold raw
    simpa only [raw,base,card_univ,Fintype.card_fin,Nat.succ_mul,pow_succ] using
      ih.extend univ

#print axioms raw_good
end ProductKernel
end Cyclic.Orders.NearFour.Exact
end
