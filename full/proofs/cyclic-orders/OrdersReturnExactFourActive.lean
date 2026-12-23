import OrdersReturnExactFourTurn
import OrdersReturnNearFourMerge
import OrdersGowersNearFourPredict
import OrdersGowersNearFourCanonical

/-! Include exactly the two input lift tuples, the clock and one active
character per fractional term, before adding the predictor characters.
The integer error coordinates require no active lift positions. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Start
variable {p n L d m e r s A t : ℕ} {B : ℝ}

open PairProof (front back)
open Priority (canonical)

lemma characters {Z : ZMod p → Vec m} (h : Lifts n Z) :
    ∃ γ : Fin m → ZMod p, ∀ x, Congruent γ x (Z x) := by
  choose γ hγ using h.character
  refine ⟨γ,fun x i => ?_⟩
  obtain ⟨z,hz⟩ := hγ i x
  exact ⟨z,by rw [hz]; ring⟩

lemma prefix_char {Z : ZMod p → Vec (r+s)} {Y : ZMod p → Vec r}
    {β : Fin r → ZMod p} (hz : Lifts n Z) (hβ : ∀ x, Congruent β x (Y x))
    (he : ∀ x i, Z x (i.castAdd s) = Y x i) :
    ∃ γ : Fin (r+s) → ZMod p, (∀ x, Congruent γ x (Z x)) ∧ ∀ i, γ (i.castAdd s) = β i := by
  obtain ⟨ξ,hξ⟩ := characters hz
  refine ⟨Fin.append β (fun i : Fin s => ξ (i.natAdd r)),?_,fun i => Fin.append_left _ _ _⟩
  intro x i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left,he]
    exact hβ x i
  | right i =>
    rw [Fin.append_right]
    exact hξ x _

structure Stack [NeZero p] (n : ℕ) (X : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (U : Vec d) where
  m : ℕ
  γ : Fin m → ZMod p
  Z : ZMod p → Vec m
  lifts : Lifts n Z
  stable : StableGrid n Z
  char : ∀ x, Congruent γ x (Z x)
  clock : Fin m
  clock_eq : γ clock = 1
  extra : Fin d → Fin m
  extra_eq : ∀ i, γ (extra i) = character p (U i)
  left : Vec m →ₗ[ℝ] Vec r
  right : Vec m →ₗ[ℝ] Vec s
  get_left : ∀ x, left (Z x) = X x
  get_right : ∀ x, right (Z x) = Y x

theorem stack (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
      ∀ {p r s d : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ (X : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Vec d),
      Lifts (A*n) X → Lifts (A*n) Y → d ≤ A*n → Nonempty (Stack (C*n) X Y U) := by
  obtain ⟨C,hC,h⟩ := stable_grid (3*A+1) (by omega)
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p r s d _ hp X Y U hX hY hd
  let Z₀ := fun x => Fin.append (X x) (Y x)
  let q : Fin (d+1) → ZMod p := Fin.cons 1 (fun i => character p (U i))
  let Z₁ := fun x => Fin.append (Z₀ x) (canonical q x)
  have hZ₀ : Lifts (A*n+A*n) Z₀ := PairProof.join_lifts hX hY
  have hZ₁ : Lifts ((3*A+1)*n) Z₁ :=
    Priority.enlarge hZ₀ q (by rw [add_mul,mul_assoc,one_mul]; omega)
  obtain ⟨l,Z,hZ,hs,he⟩ := hR hp _ hZ₁
  obtain ⟨α,hα⟩ := characters hZ₀
  have hβ : ∀ x, Congruent (Fin.append α q) x (Z₁ x) := by
    intro x i
    cases i using Fin.addCases with
    | left i => simpa only [Z₁,Fin.append_left] using hα x i
    | right i =>
      refine ⟨0,?_⟩
      simp [Z₁,canonical]
  obtain ⟨γ,hγ,hg⟩ := prefix_char hZ hβ he
  let L := (front (r+s) (d+1)).comp (front (r+s+(d+1)) l)
  have hh (x) : L (Z x) = Z₀ x := by
    unfold L
    rw [LinearMap.comp_apply]
    have hv : front (r+s+(d+1)) l (Z x) = Z₁ x := funext (he x)
    rw [hv]
    exact PairProof.front_append _ _
  refine ⟨⟨_,γ,Z,hZ,hs,hγ,(Fin.natAdd (r+s) (0 : Fin (d+1))).castAdd l,?_,
    fun i => (Fin.natAdd (r+s) i.succ).castAdd l,?_,(front r s).comp L,(back r s).comp L,?_,?_⟩⟩
  · rw [hg,Fin.append_right]
    exact Fin.cons_zero _ _
  · intro i
    rw [hg,Fin.append_right]
    exact Fin.cons_succ _ _ _
  · intro x
    rw [LinearMap.comp_apply,hh]
    exact PairProof.front_append _ _
  · intro x
    rw [LinearMap.comp_apply,hh]
    exact PairProof.back_append _ _

#print axioms stack
end Start
end Cyclic.Orders.NearFour.Exact.Test
end
