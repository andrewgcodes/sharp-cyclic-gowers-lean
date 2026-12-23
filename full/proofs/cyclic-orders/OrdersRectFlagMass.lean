import OrdersRectFlagBounds
import OrdersOrderedMass

/-! The digit law has enough mass on the actual coherent tuple at
every base point with all cutoffs equal to one. We can keep an index
for every tuple, without merging equal base digits. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Finset Gowers NearFour
open Sharp (eps Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {p m n k r : ℕ} [NeZero p]
  {U : Fin m → ZMod p} {u : ZMod p → Z m} {γ : Fin k → ZMod p}
  {V : Finset (Z m)} {ρ : ZMod p → Z m → ℝ} {w : ZMod p → ℝ}
  {H : Finset (Z m)} {j : Word r → ZMod p → ℝ}
  {D : Word r → Z m} {h : X p r} {y : Fin r → Vec m}

def pass (j : Word r → ZMod p → ℝ) (h : X p r) (x : ZMod p) :=
  ∀ a, j a (vertex h x a) = 1

def Hit (n : ℕ) (U : Fin m → ZMod p) (Z₀ : ZMod p → Vec m) (h : X p r)
    (y : Fin r → Vec m) (V : Finset (Z m)) (ρ : ZMod p → Z m → ℝ) :=
  ∀ x a (v : Z m), (∀ i, centered U (vertex h x a) i + (v i:ℝ) =
      Z₀ x i + ∑ l ∈ a, y l i) → v ∈ V ∧ eps n ≤ ρ (vertex h x a) v

def array (j : Word r → ZMod p → ℝ) (V : Finset (Z m)) (ρ : ZMod p → Z m → ℝ)
    (D : Word r → Z m) (h : X p r) :=
  mass j (fun i : V => i.val) (fun x i => ρ x i.val) D h

lemma array_nn (hp : Predictor n u γ V ρ w H) (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (x : ZMod p) (σ : Word r → V) : 0 ≤ array j V ρ D h x σ := by
  unfold array mass
  split
  · exact prod_nonneg fun a _ => mul_nonneg ((hj a).nn _) (hp.nn _ _)
  · exact le_rfl

omit [NeZero p] in
lemma hit_mass {Z₀ : ZMod p → Vec m} (hu : ∀ x i, (u x i:ℝ) = Z₀ x i - centered U x i)
    (hd : D ∅ = 0) (ha : Aligned U j h y D)
    (hh : Hit n U Z₀ h y V ρ) {x : ZMod p} (hx : pass j h x) :
    ∃ σ : Word r → V, (σ ∅).val = u x ∧ eps (n*2^r) ≤ array j V ρ D h x σ := by
  let v := fun a => u x + D a
  have hs (a) : v a ∈ V ∧ eps n ≤ ρ (vertex h x a) (v a) := by
    apply hh x a
    intro i
    have hj (a) : j a (vertex h x a) ≠ 0 := by rw [hx a]; exact one_ne_zero
    simp only [v,Pi.add_apply,Int.cast_add,hu,ha x hj a i]
    ring
  let σ := fun a => (⟨v a,(hs a).1⟩ : V)
  have hσ : (σ ∅).val = u x := by change u x + D ∅ = _; rw [hd,add_zero]
  have hc : coherent ∅ ((fun i : V => i.val) ∘ σ) D := by
    intro a
    change v a - (σ ∅).val = D a
    rw [hσ,show v a = u x + D a from rfl,add_sub_cancel_left]
  refine ⟨σ,hσ,?_⟩
  rw [array,mass,if_pos hc,amount,eps_pow]
  have hcard : (univ : Finset (Word r)).card = 2^r := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
  rw [←hcard,← prod_const]
  apply prod_le_prod (fun _ _ => (eps_pos n).le)
  intro a _
  rw [hx a,one_mul]
  exact (hs a).2

lemma array_mass {Z₀ : ZMod p → Vec m}
    (hp : Predictor n u γ V ρ w H) (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (hu : ∀ x i, (u x i:ℝ) = Z₀ x i - centered U x i)
    (hd : D ∅ = 0) (ha : Aligned U j h y D)
    (hh : Hit n U Z₀ h y V ρ) (he : eps n ≤ Cube.pr (pass j h)) :
    eps (n+n*2^r) ≤ 𝔼 x, ∑ σ : Word r → V with (σ ∅).val = u x, array j V ρ D h x σ := by
  rw [Ordered.eps_add']
  refine (mul_le_mul_of_nonneg_right he (eps_pos _).le).trans ?_
  rw [pr_expect,expect_mul]
  apply expect_le_expect
  intro x _
  split
  · next hpass =>
    rw [one_mul]
    obtain ⟨σ,hσ,hσ'⟩ := hit_mass hu hd ha hh hpass
    exact hσ'.trans (single_le_sum (f := array j V ρ D h x) (fun i _ => array_nn hp hj x i)
      (mem_filter.mpr ⟨mem_univ _,hσ⟩))
  · rw [zero_mul]
    exact sum_nonneg fun i _ => array_nn hp hj x i

#print axioms hit_mass
#print axioms array_mass
end Cyclic.Orders.Flag.Coherence
end
