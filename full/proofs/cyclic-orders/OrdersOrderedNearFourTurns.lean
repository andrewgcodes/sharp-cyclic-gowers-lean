import OrdersOrderedNearFourPhase
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace Torsion
open scoped Pointwise
variable [AddCommGroup G] [Fintype G]
variable {t : ℕ} [NeZero p]

def turnVec (Ω : Finset (Dual G)) (o : G) (γ : Fin d → Dual G) (x : G) :
    (↥Ω → ℝ) × Vec d :=
  (fun i => turns (i.val (x-o)), fun i => Int.fract (turns (γ i x)) - Int.fract (turns (γ i o)))

omit [Fintype G] in
theorem turn_lift (Ω : Finset (Dual G)) (o : G) (γ : Fin d → Dual G)
    [Finite G] (x : G) (i : Fin d) :
    phase ((turnVec Ω o γ x).2 i) = γ i (x-o) := by
  change phase (_ - _) = _
  rw [AddChar.map_sub_eq_div,exp_fract _ (AddChar.norm_apply _ _),
    exp_fract _ (AddChar.norm_apply _ _),AddChar.map_sub_eq_div]

variable {A : Finset G} (π : G →+ ZMod p)

theorem turn_patch (S : Finset G) (Ω : Finset (Dual G)) (o : G)
    (ho : o ∈ S) (h : ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖θ (x-y) - 1‖ ≤ 1/32)
    (χ : Fin d → Dual G) (hχ : ∀ x ∈ vertical π Ω, (∀ i, χ i x = 1) → t • x = 0) :
    ∃ T ⊆ S, len S ≤ 4^(d+1) * len T ∧
      ∃ Y : G → (↥Ω → ℝ) × Vec (d+1),
        (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ w ∈ T, x+y=z+w → Y x+Y y=Y z+Y w) ∧
        ∀ {J : Type} [Fintype J] (x : J → G) (c : J → ℤ),
          (∑ i, c i • Y (x i)) = 0 → t • (∑ i, c i • (x i-o)) = 0 := by
  let clock : Dual G := (ZMod.stdAddChar (N := p)).compAddMonoidHom π
  let γ : Fin (d+1) → Dual G := Fin.cons clock χ
  obtain ⟨T,hT,hsize,lo,hl⟩ := U3.Denom.quarter_box S (fun x i => turns (γ i x))
  refine ⟨T,hT,hsize,turnVec Ω o γ,?_,?_⟩
  · intro x hx y hy z hz w hw he
    apply Prod.ext
    · funext i
      have ht (u) (hu : u ∈ T) : turns (i.val (u-o)) ∈ Set.Icc (-1/8 : ℝ) (-1/8+1/4) := by
        have hh := abs_le.mp (short_turns _ (AddChar.norm_apply _ _)
          (h _ i.property _ (hT hu) _ ho))
        exact ⟨by linarith,by linarith⟩
      exact equal_pair i.val (exp_turns _ (AddChar.norm_apply _ _))
        (exp_turns _ (AddChar.norm_apply _ _)) (exp_turns _ (AddChar.norm_apply _ _))
        (exp_turns _ (AddChar.norm_apply _ _)) (ht x hx) (ht y hy) (ht z hz) (ht w hw)
        (by rw [sub_add_sub_comm,he,sub_add_sub_comm])
    · funext i
      have ht (u) (hu : u ∈ T) := Set.Ico_subset_Icc_self (hl u hu i)
      have hh := equal_pair (γ i) (exp_fract _ (AddChar.norm_apply _ _))
        (exp_fract _ (AddChar.norm_apply _ _)) (exp_fract _ (AddChar.norm_apply _ _))
        (exp_fract _ (AddChar.norm_apply _ _)) (ht x hx) (ht y hy) (ht z hz) (ht w hw) he
      simp only [turnVec,Prod.snd_add,Pi.add_apply]
      linarith
  · intro J _ x c he
    let u := ∑ i, c i • (x i-o)
    have h1 (i : ↥Ω) : i.val u = 1 := by
      refine detects i.val (fun j => x j-o) (fun j => (turnVec Ω o γ (x j)).1 i)
        (fun _ => exp_turns _ (AddChar.norm_apply _ _)) c ?_
      simpa only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,Prod.fst_zero,Pi.zero_apply] using
        congrFun (congrArg Prod.fst he) i
    have h2 (i) : γ i u = 1 := by
      refine detects (γ i) (fun j => x j-o) (fun j => (turnVec Ω o γ (x j)).2 i)
        (fun _ => turn_lift Ω o γ _ i) c ?_
      simpa only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,Prod.snd_zero,Pi.zero_apply] using
        congrFun (congrArg Prod.snd he) i
    have hπ : π u = 0 := by
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one]
      exact h2 0
    exact hχ u (vertical_mem.mpr ⟨hπ,fun θ hθ => h1 ⟨θ,hθ⟩⟩)
      (fun i => by simpa only [γ,Fin.cons_succ] using h2 i.succ)

end Torsion
end Cyclic.Orders.NearFour
end
