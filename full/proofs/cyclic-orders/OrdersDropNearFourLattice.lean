import OrdersDropNearFourFourier
import U3LinkArc
import U3ShortCount

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract
open scoped Real
open U3.Short (box Inside)

variable {p d : ℕ} [NeZero p] {Ω : Finset (Grid p d)}

def dot (θ x : Grid p d) := ∑ i, θ i * x i

lemma chord (θ x : Grid p d) (k : ℤ) (hk : (k : ZMod p) = dot θ x) :
    ‖char θ x - 1‖ = 2 * |Real.sin (π * k / p)| := by
  have he : char θ x = Complex.exp (Complex.I * (↑(2 * π * k / p : ℝ) : ℂ)) := by
    rw [char_eq,← show (k:ZMod p) = ∑ i, θ i*x i from hk,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    show |(2:ℝ)|=2 by norm_num,show (2*π*k/p)/2 = π*k/p by ring]

lemma short_chord {θ x : Grid p d} {k : ℤ} (hk : (k : ZMod p) = dot θ x)
    (hs : |(k:ℝ)| ≤ p/32) : ‖char θ x - 1‖ ≤ 1/2 := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [chord θ x k hk]
  apply (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := π * k / p)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos]
  have ht := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (k:ℝ))
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith

lemma one_arc {θ x : Grid p d} (hs : ‖char θ x - 1‖ ≤ 2/3) :
    |((dot θ x).valMinAbs : ℝ)| ≤ p/6 := by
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
    |Real.sin (π * a.valMinAbs / p)| ≤ 1/3))
  change |(a.valMinAbs:ℝ)| ≤ _
  linarith

omit [NeZero p] in
lemma exact_mod {k l : ℤ} (h : (k:ZMod p) = (l:ZMod p))
    (hs : |(k:ℝ)-(l:ℝ)| < p) : k = l := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by rw [Int.cast_sub,h,sub_self]))
  exact_mod_cast hs

lemma multiple_arc {n : ℕ} {θ x : Grid p d}
    (hs : ∀ j : ℕ, j ≤ 2^n → ‖char θ (j•x)-1‖ ≤ 2/3) :
    |((dot θ x).valMinAbs:ℝ)| ≤ p/(2:ℝ)^n := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h (j : ℕ) (hj : j ≤ 2^n) := one_arc (hs j hj)
  have hx := h 1 Nat.one_le_two_pow
  rw [one_smul] at hx
  have hh (j : ℕ) (hj : j ≤ 2^n) :
      (dot θ (j•x)).valMinAbs = (j:ℤ) * (dot θ x).valMinAbs := by
    induction j with
    | zero => simp [dot]
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←ih (by omega)]
      apply exact_mod (p:=p)
      · rw [Int.cast_add,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,succ_nsmul]
        simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
      · rw [Int.cast_add]
        refine (abs_sub _ _).trans_lt ?_
        have he := abs_add_le ((dot θ (j•x)).valMinAbs : ℝ) ((dot θ x).valMinAbs:ℝ)
        linarith only [h j (by omega), h (j+1) hj, hx, he, hp]
  have he := h (2^n) le_rfl
  rw [hh _ le_rfl,Int.cast_mul,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^n)] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  linarith only [he,hp]

abbrev Index (Ω : Finset (Grid p d)) := Fin d ⊕ ↥Ω
abbrev Lift (Ω : Finset (Grid p d)) := Index Ω → ℤ

def base (x : Lift Ω) : Grid p d := fun i => x (.inl i)

def valid (Ω : Finset (Grid p d)) : Submodule ℤ (Lift Ω) where
  carrier := {z | ∀ θ : ↥Ω, (z (.inr θ):ZMod p) = dot θ.val (base z)}
  zero_mem' := by intro θ; simp [dot,base]
  add_mem' := by
    intro x y hx hy θ
    rw [Pi.add_apply,Int.cast_add,hx θ,hy θ]
    simp only [base,dot,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
  smul_mem' := by
    intro m x hx θ
    rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,hx θ]
    simp only [base,dot,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def lift (Ω : Finset (Grid p d)) (z : Sharp.Z d) : Lift Ω
  | .inl i => z i
  | .inr θ => (dot θ.val (red p z)).valMinAbs

omit [NeZero p] in
lemma valid_lift (z : Sharp.Z d) : lift Ω z ∈ valid Ω := by
  intro θ
  exact ZMod.coe_valMinAbs _

lemma lift_short {n : ℕ} (P : Law (Grid p d)) (z : Sharp.Z d)
    (hz : ∀ i, |(z i:ℝ)| ≤ p/(2:ℝ)^n)
    (hv : ∀ j : ℕ, j ≤ 2^n → (∑ x, |P.mass (x+j•red p z)-P.mass x|) ≤ 1/3) :
    Inside (p/(2:ℝ)^n) (lift (spectrum P) z) := by
  rintro (i|θ)
  · exact hz i
  · exact multiple_arc (fun j hj => near P θ.property (hv j hj))

lemma count (P : Law (Grid p d)) {m : ℕ} (hm : 1 ≤ m)
    (hH : (convPow P m).H ≤ (m:ℝ)*Real.log 2)
    {Λ : Submodule ℤ (Lift (spectrum P))} (hv : Λ ≤ valid (spectrum P)) :
    (box Λ ((p:ℝ)/32)).ncard ≤ 2^(m+3) := by
  let M := (U3.Short.box_finite Λ ((p:ℝ)/32)).toFinset
  have hh (x) (hx : x ∈ M) : x ∈ valid (spectrum P) ∧ Inside ((p:ℝ)/32) x := by
    have h := (U3.Short.box_finite Λ ((p:ℝ)/32)).mem_toFinset.mp hx
    exact ⟨hv h.1,h.2⟩
  have hi : Set.InjOn base (M : Set (Lift (spectrum P))) := by
    intro x hx y hy he
    obtain ⟨hx,sx⟩ := hh x hx
    obtain ⟨hy,sy⟩ := hh y hy
    funext i
    apply exact_mod (p:=p)
    · rcases i with i|θ
      · exact congrFun he i
      · rw [hx θ,hy θ,he]
    · have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
      exact (abs_sub _ _).trans_lt (by linarith [sx i,sy i])
  have hc := arc_bound P hm hH (M.image base) (by
    intro θ hθ x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact short_chord ((hh z hz).1 ⟨θ,hθ⟩) ((hh z hz).2 _))
  rw [card_image_of_injOn hi,← Set.ncard_coe_finset] at hc
  simpa only [M,Set.Finite.coe_toFinset] using hc

end Extract
end Cyclic.Orders.NearFour
end
