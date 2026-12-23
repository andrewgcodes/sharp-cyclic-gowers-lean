import OrdersTensorPure

/-! Apply the uniform angular test to the original
function, all three line directions and every supported
square. The functional of the dictionary is fixed first. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {S} {i : Fin 3}
    {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
open Reclose (Tube shear)
variable {m : ℕ} {l : Vec (S.q+S.width) →ₗ[ℝ] ℝ}


theorem Sheet.Prepared.angles [NeZero p] (h : S.Prepared D F n r q a) (hf : Separate3 D F)
    (hl : Tube S.fullMap (eps m) l) :
    ∃ α : ℝ →ₗ[ℝ] ℝ, ∀ (i : Fin 3) (x y : ZMod p) (u : Point (ZMod p)),
      Quad (D ∘ point i x y) u → ∃ z : ℤ,
      |(l.comp (shear S.mixedTop)) (alt4 (S.mixedInput ∘ point i x y) u) +
        α (alt4 (S.table ∘ point i x y) u) - z| ≤ eps m * (4*S.radius n) := by
  obtain ⟨G,hG⟩ := h.realized
  obtain ⟨α,hα⟩ := Reclose.angular (p:=p) S.mixedTop hl (eps_pos _).le
  refine ⟨α,?_⟩
  intro i x y u hu
  obtain ⟨hq,hy⟩ := h.ordinary.line hf hu
  exact hα (G:=G ∘ point i x y) (C:=S.table ∘ point i x y)
    (w:=S.mixedInput ∘ point i x y) hu hq hy
    (fun _ ht => (hG _ ht).1) (fun _ ht => (hG _ ht).2.1) (fun _ ht => (hG _ ht).2.2)

lemma Sheet.radius_small (S : Sheet p) (hw : S.width ≤ 2^m) :
    eps (2*n+m+10) * (4*S.radius n) ≤ 1/64 := by
  have hh : (S.width:ℝ) ≤ 2^m := by exact_mod_cast hw
  have h₀ : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have ht : S.radius n ≤ 2^(2*n+m+1) := by
    rw [Sheet.radius,pow_succ,pow_add _ (2*n),mul_two]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h₀)
      ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (mul_comm _ _))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 4)) (eps_pos _).le).trans
  rw [eps,pow_add _ (2*n+m) 10,pow_add _ (2*n+m) 1]
  field_simp
  norm_num

#print axioms Sheet.Prepared.angles
#print axioms Sheet.radius_small

end Cyclic.Orders.Joint.Response
end
