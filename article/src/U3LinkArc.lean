import U3NetworkDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Combinatorics.Pigeonhole

/-!
The compact-dual argument can be made on the finite plane. Two short
ordinary coordinates and one coordinate per large Fourier coefficient
will be enough to recover all the required lifts.
-/
noncomputable section
namespace Cyclic.U3.Lifts
open Finset U3Network
open Cube (len)
open scoped Classical ComplexConjugate Real
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

def dot (θ x : Plane p) := θ.1 * x.1 + θ.2 * x.2

omit [NeZero p] in
lemma dot_sub (θ x y : Plane p) : dot θ (x-y) = dot θ x - dot θ y := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub,mul_sub]
  abel

lemma chord (θ x : Plane p) (k : ℤ) (hk : (k : ZMod p) = dot θ x) :
    ‖chi θ x - 1‖ = 2 * |Real.sin (π * k / p)| := by
  have he : chi θ x = Complex.exp (Complex.I * (↑(2 * π * k / p : ℝ) : ℂ)) := by
    rw [chi,Gowers.chi,Gowers.chi,← AddChar.map_add_eq_mul,← show (k:ZMod p) =
      θ.1*x.1 + θ.2*x.2 from hk,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    show |(2:ℝ)|=2 by norm_num,show (2*π*k/p)/2 = π*k/p by ring]

lemma short_chord {θ x : Plane p} {k : ℤ} (hk : (k : ZMod p) = dot θ x)
    (hs : |(k:ℝ)| ≤ p/32) : ‖chi θ x - 1‖ ≤ 1/4 := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [chord θ x k hk]
  apply (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := π * k / p)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos]
  have ht := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (k:ℝ))
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith

lemma lift_bound {θ x : Plane p} (hs : ‖chi θ x - 1‖ ≤ 1/32) :
    |((dot θ x).valMinAbs : ℝ)| ≤ p/128 := by
  let a := dot θ x
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ha : |(a.valMinAbs:ℝ)| * 2 ≤ p := by
    have hl := a.natAbs_valMinAbs_le
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast (show a.valMinAbs.natAbs*2 ≤ p by omega)
  rw [chord θ x a.valMinAbs (ZMod.coe_valMinAbs _)] at hs
  have hab : |π * a.valMinAbs / p| ≤ π/2 := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos,div_le_iff₀ hp]
    nlinarith [Real.pi_pos]
  have he := Real.mul_abs_le_abs_sin hab
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos,
      show 2 / π * (π * |(a.valMinAbs:ℝ)| / p) = 2*|(a.valMinAbs:ℝ)|/p by
        field_simp] at he
  have h := (div_le_iff₀ hp).mp (he.trans (by linarith only [hs] :
    |Real.sin (π * a.valMinAbs / p)| ≤ 1/64))
  change |(a.valMinAbs:ℝ)| ≤ _
  linarith

def cell (x : ZMod p) : Fin 32 :=
  ⟨32*x.val / p, (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (by decide))⟩

lemma cell_bound (x y : ZMod p) (h : cell x = cell y) :
    |(x.val:ℝ) - y.val| ≤ p/32 := by
  have hx : (cell x).val * p ≤ 32*x.val := Nat.div_mul_le_self _ _
  have hy : 32*y.val < ((cell y).val + 1)*p :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mp (Nat.lt_succ_self _)
  have hz : (cell y).val * p ≤ 32*y.val := Nat.div_mul_le_self _ _
  have hw : 32*x.val < ((cell x).val + 1)*p :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mp (Nat.lt_succ_self _)
  rw [h] at hx hw
  simp only [Nat.add_mul,Nat.one_mul] at hy hw
  have h1 : (32:ℝ)*y.val ≤ 32*x.val+p := by exact_mod_cast (show 32*y.val ≤ 32*x.val+p by omega)
  have h2 : (32:ℝ)*x.val ≤ 32*y.val+p := by exact_mod_cast (show 32*x.val ≤ 32*y.val+p by omega)
  rw [abs_le]
  constructor <;> linarith

lemma choose_cells (S : Finset (Plane p)) :
    ∃ T ⊆ S, len S / 1024 ≤ len T ∧ ∀ x ∈ T, ∀ y ∈ T,
      |(x.1.val:ℝ)-y.1.val| ≤ p/32 ∧ |(x.2.val:ℝ)-y.2.val| ≤ p/32 := by
  let f := fun x : Plane p => (cell x.1,cell x.2)
  obtain ⟨b,_,hb⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := S) (t := univ) (f := f) (b := len S / 1024) (w := fun _ => (1:ℝ))
    (fun _ _ => mem_univ _) univ_nonempty (by
      simp [Fintype.card_prod,nsmul_eq_mul,len]; linarith)
  refine ⟨_,filter_subset (fun x => f x = b) S,by simpa [len] using hb,?_⟩
  intro x hx y hy
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact ⟨cell_bound _ _ (congrArg Prod.fst he),cell_bound _ _ (congrArg Prod.snd he)⟩

#print axioms lift_bound
#print axioms choose_cells
end Cyclic.U3.Lifts
