import OrdersNetworkExactFourReturnDefs

/-! Match the four named corner slots with the two-dimensional Gowers
cube. Only the empty slot is required on the right of Cauchy–Schwarz. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}
namespace Smoothing

def index4 (w : Finset (Fin 2)) : Fin 4 :=
  if 0 ∈ w then if 1 ∈ w then 3 else 1 else if 1 ∈ w then 2 else 0

omit [NeZero p] in
lemma square_eq (F : Fin 4 → ZMod p → ℂ) (h : Pair p) (x : ZMod p) :
    cube (F ∘ index4) (Spectrum.vecTwo p h) x = Cubic.mixed F h x := by
  have he : (univ : Finset (Finset (Fin 2))) = {∅,{0},{1},{0,1}} := by decide
  rw [cube,he,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),prod_singleton]
  simp [index4,twist,vertex,Cubic.mixed,add_assoc,mul_assoc]
  exact Or.inl rfl

def square (F : Fin 4 → ZMod p → ℂ) : ℂ := 𝔼 h : Pair p, 𝔼 x, Cubic.mixed F h x

lemma square_gowers (F : Fin 4 → ZMod p → ℂ) :
    square F = Gowers.mixed (F ∘ index4) := by
  unfold square Gowers.mixed
  apply Fintype.expect_equiv (Spectrum.vecTwo p)
  intro h
  exact expect_congr rfl fun x _ => (square_eq F h x).symm

lemma square_cs {F : Fin 4 → ZMod p → ℂ} (hF : ∀ i, Bdd (F i)) :
    ‖square F‖ ≤ Gowers.U 2 (F 0) := by
  rw [square_gowers]
  apply (gowers_CS _).trans
  rw [← mul_prod_erase _ _ (mem_univ ∅)]
  exact mul_le_of_le_one_right (U_nonneg _ _) (prod_le_one (fun _ _ => U_nonneg _ _)
    fun _ _ => U_one_bound _ (hF _))

lemma square_diag (f : ZMod p → ℂ) :
    (square (fun _ => f)).re = Gowers.U 2 f ^ 4 := by
  rw [square_gowers]
  change (Gowers.mixed (fun _ : Finset (Fin 2) => f)).re = _
  rw [← U_pow (by decide : 0 < 2),Complex.ofReal_re];rfl

def two (F : Fin 4 → ZMod p → ℂ) (y z : ZMod p) (i : Fin 4) (x : ZMod p) :=
  F i (x+y) * conj (F i (x+z))

omit [NeZero p] in
lemma two_mixed (F : Fin 4 → ZMod p → ℂ) (y z : ZMod p) (h : Pair p) (x) :
    Cubic.mixed (two F y z) h x = Cubic.mixed F h (x+y) * conj (Cubic.mixed F h (x+z)) := by
  simp only [Cubic.mixed,two,map_mul,Complex.conj_conj,add_right_comm x h.1 y,
    add_right_comm x h.1 z,add_right_comm (x+h.1) h.2 y,add_right_comm (x+h.1) h.2 z,
    add_right_comm x h.2 y,add_right_comm x h.2 z]
  ac_rfl

omit [NeZero p] in
lemma two_bdd {F : Fin 4 → ZMod p → ℂ} (hf : ∀ i, Bdd (F i)) (y z i) :
    Bdd (two F y z i) := by
  intro x
  rw [two,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)

lemma fourth {F : Fin 4 → ZMod p → ℂ} (hf : ∀ i, Bdd (F i)) (y z) :
    (square (two F y z)).re ^ 4 ≤ (square (two (fun _ => F 0) y z)).re := by
  have h := (Complex.abs_re_le_norm _).trans (square_cs (two_bdd hf y z))
  change _ ≤ (square (fun _ => two F y z 0)).re
  rw [square_diag]
  simpa only [Even.pow_abs (by decide : Even 4)] using
    pow_le_pow_left₀ (abs_nonneg _) h 4

#print axioms fourth
end Smoothing
end Cyclic.Orders.NearFour.Exact.Cubic
end
