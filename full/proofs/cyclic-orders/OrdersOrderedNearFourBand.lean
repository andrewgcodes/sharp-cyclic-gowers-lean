import OrdersOrderedNearFourBasic
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open U3.Denom
variable [NeZero p]

theorem cast_div (u : ℤ) (a : ZMod p) (h : (u : ZMod p) = a) :
    ∃ m : ℤ, (u:ℝ)/p = (a.val:ℝ)/p + m := by
  have hh : (u - (a.val:ℤ) : ℤ) ∈ ({i : ℤ | (i:ZMod p) = 0} : Set ℤ) := by
    simp [h]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hh
  refine ⟨m,?_⟩
  have he : (u:ℝ) - (a.val:ℝ) = p * (m:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp
  linarith

def band (β : Vec d) (s : Fin d → ℤ) (x : ZMod p) : Vec d :=
  fun i => Int.fract (affine β s x i) - Int.fract (β i)

omit [NeZero p] in
theorem band_bound (β : Vec d) (s : Fin d → ℤ) (x : ZMod p) (i : Fin d) :
    |band β s x i| ≤ 1 := by
  rw [band,abs_le]
  constructor <;> linarith [Int.fract_nonneg (affine β s x i),Int.fract_lt_one (affine β s x i),
    Int.fract_nonneg (β i),Int.fract_lt_one (β i)]

theorem band_char (β : Vec d) (s : Fin d → ℤ) (i : Fin d) (x : ZMod p) :
    ∃ m : ℤ, band β s x i = (((s i:ZMod p)*x).val:ℝ)/p + m := by
  obtain ⟨m,hm⟩ := cast_div (s i * x.val) ((s i:ZMod p)*x) (by simp)
  refine ⟨m - ⌊affine β s x i⌋ + ⌊β i⌋,?_⟩
  simp only [band,Int.fract,affine,Int.cast_add,Int.cast_sub]
  rw [Int.cast_mul,Int.cast_natCast] at hm
  linarith

theorem band_reg (β : Vec d) (s : Fin d → ℤ) : Regular (3*d) (band (p := p) β s) := by
  let digit := ↥(Finset.Icc (-3:ℤ) 3)
  let dec := fun (v : Fin d → digit) i => ((v i).val:ℝ)
  have he (x y : ZMod p) (i : Fin d) :
      ∃ m : digit, (m.val:ℝ) = defect (band β s) (x,y) i := by
    let a : ZMod p := s i
    obtain ⟨b,hb⟩ := band_char β s i x
    obtain ⟨c,hc⟩ := band_char β s i y
    obtain ⟨u,hu⟩ := band_char β s i (x+y)
    obtain ⟨v,hv⟩ := cast_div ((a*x).val + ((a*y).val:ℤ)) (a*(x+y)) (by simp [mul_add])
    rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast,add_div] at hv
    have h : ((v+b+c-u:ℤ):ℝ) = defect (band β s) (x,y) i := by
      dsimp only [a] at hv
      simp only [defect,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
      linarith
    have hle : |((v+b+c-u:ℤ):ℝ)| ≤ 3 := by
      rw [h,defect,Pi.sub_apply,Pi.add_apply]
      exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _)
        (band_bound β s (x+y) i)).trans (by linarith [band_bound β s x i,band_bound β s y i]))
    have h' : |v+b+c-u| ≤ (3:ℤ) := by exact_mod_cast hle
    exact ⟨⟨v+b+c-u,mem_Icc.mpr (abs_le.mp h')⟩,h⟩
  have hh : Cube.values (defect (band (p := p) β s)) ⊆ univ.image dec := by
    intro w hw
    simp only [Cube.values,mem_image] at hw
    obtain ⟨⟨x,y⟩,_,rfl⟩ := hw
    choose f hf using he x y
    exact mem_image.mpr ⟨f,mem_univ _,funext hf⟩
  apply (card_le_card hh).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  norm_num [digit,Int.card_Icc]

end GraphLift
end Cyclic.Orders.NearFour
end
