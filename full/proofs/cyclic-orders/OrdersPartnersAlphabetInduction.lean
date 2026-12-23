import OrdersPartnersAlphabetRows
import OrdersPartnersAlphabetFrequent
import OrdersPartnersAlphabetOne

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

/-- For a specified axis choose one common list. Only the tags depend
on the axis value. -/
def Across (B : Balls V) (t m J : ℕ) (A : Finset V) (f : (Fin r → H) → V) (i : Fin r) :=
  ∃ d ≤ m, ∃ P : Fin d → V, (∀ j, P j ∈ A) ∧ ∃ S : H → Finset V,
    (∀ y, (S y).card ≤ J) ∧ ∀ x, ∃ v ∈ S (x i), Fits B t m P (f x - v)

theorem along [Module ℚ V] (hB : Short.Lift.Stable B)
    (ha : A.card ≤ 2^m) (hd : D.card ≤ j) (f : (Fin (r+1) → H) → V)
    (h : Partial B t D f) (i : Fin (r+1))
    (ih : ∀ g : (Fin r → H) → V, (∀ x, g x ∈ A) → Partial B t D g → Covered B t m j A g)
    (hf : ∀ x, f x ∈ A) : Across B t (rowsize m) (j^9) A f i := by
  let F := fun y (z : Fin r → H) => f (i.insertNth (α := fun _ => H) y z)
  have hF (y) : Partial B t D (F y) := by
    intro l z a b
    simp only [F,Fin.insertNth_update]
    exact h _ _ _ _
  have hδ (a b : H) (z : Fin r → H) :
      ∃ v ∈ D, B.near t (F a z + F b z - F (a+b) z - v) := by
    simpa only [defect,F,Fin.update_insertNth] using
      h i (i.insertNth (α := fun _ => H) 0 z) a b
  obtain ⟨d,hL,P,hp,ht⟩ := rows hB ha hd F (fun y => ih _ (fun _ => hf _) (hF y)) hδ
  unfold Tags at ht
  choose S hs hs' using ht
  refine ⟨d,hL,P,hp,S,hs,?_⟩
  intro x
  simpa only [F,Fin.insertNth_self_removeNth] using hs' (x i) (i.removeNth x)

theorem join_axes
    (hd : D.card ≤ j) (hj : 0 < j) (hm : 1 ≤ m)
    {i l : Fin r} (hi : i ≠ l) (f : (Fin r → H) → V)
    (h : Partial B t D f) (ha : Across B t m j A f i) (hb : Across B t m j A f l) :
    ∃ d ≤ m+m, ∃ P : Fin d → V, (∀ u, P u ∈ A) ∧
      Tags (4*j*j*(4*j*j)*j) (Fits B t ((m+1)*11) P) f := by
  obtain ⟨d,h₁,P,hP,S,hs,hf⟩ := ha
  obtain ⟨e,h₂,Q,hQ,T,ht,hg⟩ := hb
  let U := Fin.append P Q
  let M := combined B (m*t) m U
  refine ⟨d+e,Nat.add_le_add h₁ h₂,U,?_,?_⟩
  · intro u
    cases u using Fin.addCases with
    | left u => rw [show U _ = _ from Fin.append_left P Q u]; exact hP _
    | right u => rw [show U _ = _ from Fin.append_right P Q u]; exact hQ _
  have h₃ : ∀ x, ∃ v ∈ S (x i), M.near 1 (f x-v) := by
    intro x
    obtain ⟨v,hv,hw⟩ := hf x
    exact ⟨v,hv,to_combined (Thick.mono hw le_rfl (fun _ hy => hy.left Q))⟩
  have h₄ : ∀ x, ∃ v ∈ T (x l), M.near 1 (f x-v) := by
    intro x
    obtain ⟨v,hv,hw⟩ := hg x
    exact ⟨v,hv,to_combined (thick_right P hw)⟩
  have h₅ : Partial M 1 D f := by
    intro u x a b
    obtain ⟨v,hv,hv'⟩ := h u x a b
    exact ⟨v,hv,(fits_near hv' hm U).small⟩
  obtain ⟨Z,hZ,hz⟩ := simultaneous M S T hj hs ht hd hi f h₃ h₄ h₅
  refine ⟨Z,hZ,?_⟩
  intro x
  obtain ⟨z,hz,h'⟩ := hz x
  exact ⟨z,hz,fits_large h'⟩

lemma tag_power (hn : 2 ≤ n) (h : 45*c+4 ≤ a) :
    let J := ((2:ℕ)^(c*n))^9
    4*J*J*(4*J*J)*J ≤ 2^(a*n) := by
  dsimp
  rw [show 4 = (2:ℕ)^2 from rfl,← pow_mul]
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right n h])

theorem step (h : Statement (r+1)) : Statement (r+2) := by
  obtain ⟨c,hc,ih⟩ := h
  have hg := growth_row (Growth.base.pow c)
  obtain ⟨a,ha⟩ := (hg.add (Growth.const 1)).mul (Growth.const 11)
  let C := 45*c+4+a
  refine ⟨C,by unfold C; omega,?_⟩
  intro n m t hn hm H V _ _ _ _ B hB D hD A hA f hf h
  have hmc : m ≤ m^c := Nat.le_self_pow (by omega) m
  have hJ := hD.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left _ hc))
  have hrow (i : Fin (r+2)) : Across B t (rowsize (m^c)) ((2^(c*n))^9) A f i :=
    along hB (hA.trans (Nat.pow_le_pow_right (by decide) hmc)) hJ f h i
      (ih hn hm B hB D hD A hA) hf
  have hm' : 1 ≤ rowsize (m^c) := by unfold rowsize; omega
  have hd := hJ.trans (Nat.le_self_pow (by decide : 9 ≠ 0) _)
  obtain ⟨d,hL,P,hP,ht⟩ := join_axes hd (by positivity) hm'
    (show (0 : Fin (r+2)) ≠ 1 by simp) f h (hrow 0) (hrow 1)
  have hu : (rowsize (m^c)+1)*11 ≤ m^C :=
    (ha m (hn.trans hm)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  exact pad hf hP (hL.trans (by omega)) ht hu (tag_power hn (by unfold C; omega))

theorem all (r : ℕ) (hr : 1 ≤ r) : Statement r := by
  cases r with
  | zero => omega
  | succ r =>
    clear hr
    induction r with
    | zero => exact one
    | succ r ih => exact step ih

#print axioms all

end Cyclic.Orders.Agreement.Alphabet
end
