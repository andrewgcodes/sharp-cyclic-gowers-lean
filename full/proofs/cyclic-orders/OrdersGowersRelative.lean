import OrdersGowersRelativeAppend
import GowersFourier

/-! Sum over every represented frequency with its own hidden lifts.
The same character list and the same test work for the entire packet. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset Gowers
open NearFour (Vec BiAffine)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d e n : ℕ} [NeZero p] {γ : Fin m → ZMod p} {i : Fin m}
  {U : Vec d} {P : BiAffine m m} {Q : Fin d → BiAffine m m}
  {x y : Vec m}

def fourierMass (g : ZMod p → ℂ) (R : ZMod p → Prop) :=
  ∑ ν, if R ν then ‖hat g ν‖^2 else 0

theorem fourierMass.mono (g : ZMod p → ℂ) {R S : ZMod p → Prop}
    (h : ∀ ν, R ν → S ν) : fourierMass g R ≤ fourierMass g S := by
  refine sum_le_sum fun ν _ => ?_
  split
  next hr => rw [if_pos (h _ hr)]
  split <;> positivity

theorem tracks_mass (hd : d ≤ 2^n) (hi : γ i = 1) (g : ZMod p → ℂ) :
    fourierMass g (Represents n U P Q x y) ≤
      fourierMass g (Tracks γ (frequencies p (rounded U)) (2^(2*n+1))
        (form i (rounded U) P Q x y)) :=
  fourierMass.mono g fun _ hv => hv.tracks hd hi

theorem tracks_mass_joined (hd : d ≤ 2^n) (hi : γ i = 1)
    (ψ : Fin e → ZMod p) (g : ZMod p → ℂ) :
    fourierMass g (Represents n U P Q x y) ≤
      fourierMass g (NearFour.Exact.Tracks (Fin.append γ (frequencies p (rounded U)))
        ψ (2^(2*n+1)) (joined i (rounded U) P Q x y)) :=
  fourierMass.mono g fun _ hv => hv.tracks_joined hd hi ψ

lemma translate_mass (g : ZMod p → ℂ) {S : Finset (ZMod p)} {ξ : ZMod p}
    (h : ∀ a ∈ S, Represents n U P Q x y (ξ+a)) :
    (∑ a ∈ S, ‖hat g (ξ+a)‖^2) ≤ fourierMass g (Represents n U P Q x y) := by
  let T : Finset (ZMod p) := univ.filter (Represents n U P Q x y)
  have ht : S.image (ξ+·) ⊆ T := by
    intro ν hν
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hν
    exact mem_filter.mpr ⟨mem_univ _,h a ha⟩
  rw [fourierMass,← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun ν => ‖hat g ν‖^2)
    ht (fun _ _ _ => sq_nonneg _))
  rw [sum_image (by intro a _ b _ h; exact add_left_cancel h)]

theorem packet_mass (hd : d ≤ 2^n) (hi : γ i = 1) (U : Vec d)
    (P : BiAffine m m) (Q : Fin d → BiAffine m m)
    (Z : ZMod p → Vec m) (f : ZMod p → ℂ) {η : ℝ}
    {S : Finset (ZMod p)} {D : ZMod p × ZMod p → Prop} {ξ : ZMod p × ZMod p → ZMod p}
    (h : ∀ z, D z → η ≤ ∑ a ∈ S, ‖hat (delta z.1 (delta z.2 f)) (ξ z+a)‖^2)
    (hr : ∀ z, D z → ∀ a ∈ S, Represents n U P Q (Z z.1) (Z z.2) (ξ z+a)) :
    ∀ z, D z → η ≤ fourierMass (delta z.1 (delta z.2 f))
      (Tracks γ (frequencies p (rounded U)) (2^(2*n+1))
        (form i (rounded U) P Q (Z z.1) (Z z.2))) := by
  intro z hz
  exact (h z hz).trans ((translate_mass _ (hr z hz)).trans (tracks_mass hd hi _))

#print axioms tracks_mass
#print axioms tracks_mass_joined
#print axioms packet_mass
end Cyclic.Orders.Relative
end
