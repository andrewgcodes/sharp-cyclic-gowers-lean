import OrdersDenomFlagPolar

/-! Only the full vertex contributes to the permutation sum. The number
of translated copies cancels all but one reciprocal factorial. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour (Vec)
open NearFour.Exact (edge)
open scoped Classical
set_option autoImplicit false
variable {p r m : ℕ}

/-- Averaging over exactly the step slots leaves the linear slot fixed. -/
def symTensor (T : Tensor r m) : Tensor r m := (r.factorial:ℝ)⁻¹ • Polar.orbit T

lemma symTensor_eval (T : Tensor r m) (z : Fin r → Vec m) :
    symTensor T z = (r.factorial:ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin r), T (z ∘ σ) := by
  rw [← Polar.orbit_eval]; rfl

lemma symTensor_symm (T : Tensor r m) (z : Fin r → Vec m) (σ : Equiv.Perm (Fin r)) :
    symTensor T (z ∘ σ) = symTensor T z := by
  change (r.factorial:ℝ)⁻¹ • Polar.orbit T (z ∘ σ) =
    (r.factorial:ℝ)⁻¹ • Polar.orbit T z
  rw [Polar.orbit_symm]

namespace Polar

lemma factorial_factor (hr : 0 < r) :
    (copiesDiag r:ℝ) * ((-1:ℝ)^r * (scalar r)^r) = (r.factorial:ℝ)⁻¹ := by
  have h : (r.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [copiesDiag,Nat.cast_pow,← mul_pow,scalar,neg_one_mul,neg_neg,
    show ((r.factorial:ℝ)⁻¹)^r = ((r.factorial:ℝ)⁻¹)^(r-1)*(r.factorial:ℝ)⁻¹ by
      rw [← pow_succ,Nat.sub_add_cancel hr],← mul_assoc,← mul_pow,
    mul_inv_cancel₀ h,one_pow,one_mul]

def vertexTerm (V : X p r → Dual m) (a : X p r) (b c : ZMod p)
    (w : Word r) (h : X p r) : Dual m :=
  ((-1:ℝ)^w.card) • V (fun i => a i + vertex (fun l => c*h l) b w)

lemma partial_lower (V : X p r → Dual m) (a : X p r) (b c : ZMod p)
    (w : Word r) (hw : w ≠ univ) : Lower (vertexTerm V a b c w) := by
  obtain ⟨k,hk⟩ : ∃ k, k ∉ w := by
    by_contra! h
    exact hw (eq_univ_of_forall h)
  apply Lower.omit_at k
  intro x y
  have he : vertex (fun l => c*Function.update x k y l) b w =
      vertex (fun l => c*x l) b w := by
    unfold vertex
    congr 1
    exact sum_congr rfl fun i hi => congrArg (c * ·)
      (Function.update_of_ne (show i ≠ k from fun h => hk (h ▸ hi)) _ _)
  rw [vertexTerm,vertexTerm,he]

def edges (Z : ZMod p → Vec m) (T : Tensor r m) (s h : X p r) : Dual m :=
  T fun i => edge Z (s i) (h i)

def residual (Z : ZMod p → Vec m) (T : Tensor r m) (s a : X p r) (b c : ZMod p)
    (C : Fin r → Vec m) (h : X p r) : Dual m :=
  (∑ w ∈ (univ : Finset (Word r)).erase univ, vertexTerm (edges Z T s) a b c w h) +
    ((-1:ℝ)^r) • (T (fun i => C i + ∑ j, scalar r • Z (h j)) -
      (scalar r)^r • orbit T (Z ∘ h))

lemma residual_lower (Z : ZMod p → Vec m) (T : Tensor r m) (s a : X p r) (b c : ZMod p)
    (C : Fin r → Vec m) : Lower (residual Z T s a b c C) :=
  (Lower.sum ((univ : Finset (Word r)).erase univ) (vertexTerm (edges Z T s) a b c)
    (fun w hw => partial_lower _ _ _ _ w (mem_erase.mp hw).1)).add
    ((leading Z T C).smul ((-1:ℝ)^r))

lemma one_copy (Z : ZMod p → Vec m) (T : Tensor r m) (s a : X p r) (b c : ZMod p)
    (C : Fin r → Vec m) (h : X p r)
    (hf : ∀ i, edge Z (s i) (a i + vertex (fun l => c*h l) b univ) =
      C i + ∑ l, scalar r • Z (h l)) :
    (∑ w : Word r, vertexTerm (edges Z T s) a b c w h) =
    ((-1:ℝ)^r * (scalar r)^r) • orbit T (Z ∘ h) + residual Z T s a b c C h := by
  have he : vertexTerm (edges Z T s) a b c univ h =
      ((-1:ℝ)^r) • T (fun i => C i + ∑ j, scalar r • Z (h j)) := by
    simp only [vertexTerm,edges,hf,card_univ,Fintype.card_fin]
  rw [← sum_erase_add _ _ (mem_univ (univ : Word r)),he,residual,smul_sub,mul_smul]
  abel

lemma assemble (hr : 0 < r) (Z : ZMod p → Vec m) (T : Tensor r m) (s a : X p r)
    (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p)
    (C : Fin (copiesDiag r) → Fin r → Vec m) (S : X p r → Prop)
    (hf : ∀ h, S h → ∀ j i, edge Z (s i) (a i + vertex (fun l => c*h l) (b j) univ) =
      C j i + ∑ l, scalar r • Z (h l)) :
    ∃ L : Fin r → X p r → Dual m, Proper L ∧ ∀ h, S h →
      phase (edges Z T s) a b c h = symTensor T (Z ∘ h) + ∑ i, L i h := by
  let R := fun j => residual Z T s a (b j) c (C j)
  obtain ⟨L,hL,hR⟩ := Lower.sum univ R (fun j _ => residual_lower _ _ _ _ _ _ _)
  refine ⟨L,hL,?_⟩
  intro h hh
  have he (j) : (∑ w : Word r, vertexTerm (edges Z T s) a (b j) c w h) =
      ((-1:ℝ)^r * (scalar r)^r) • orbit T (Z ∘ h) + R j h :=
    one_copy Z T s a _ c _ h (hf h hh j)
  change (∑ j, ∑ w : Word r, vertexTerm (edges Z T s) a (b j) c w h) = _
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,factorial_factor hr,← hR]
  rfl

#print axioms factorial_factor
#print axioms assemble
end Polar
end Cyclic.Orders.Flag
end
