import OrdersDropNearFourDigits
import OrdersDropExactFourGraphDefs
import U3ShortCoordinatesCore

/-! Counting points of a dilation by reduction in an integral basis. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Kernel
open Module
open U3.Short (Inside box box_finite asMem asMem_val K mem_K)
variable {ι : Type} [Fintype ι] {R : ℝ} {p m r n d : ℕ} {a : ι} {L : Submodule ℤ (ι → ℤ)}


lemma dilation (L : Submodule ℤ (ι → ℤ)) (hm : 0 < m) (R : ℝ) :
    (box L (m*R)).ncard ≤ (2*m)^finrank ℤ L * (box L R).ncard := by
  let r := finrank ℤ L
  let N := 2*m
  have hN : 0 < N := Nat.mul_pos (by decide) hm
  let : NeZero N := ⟨hN.ne'⟩
  let S := (box_finite L (m*R)).toFinset
  let T := (box_finite L R).toFinset
  let b := (finBasis ℤ L).equivFun
  let x (u : S) : L := ⟨u.val,((box_finite _ _).mem_toFinset.mp u.property).1⟩
  let F : S → Sharp.Grid N r := fun u => Sharp.red N (b (x u))
  have small (u : S) : Inside (m*R) u.val :=
    ((box_finite _ _).mem_toFinset.mp u.property).2
  have key (u v : S) (he : F u = F v) :
      ∃ y : T, u.val - v.val = (N:ℤ) • y.val := by
    have h (i) : ∃ z : ℤ, b (x u) i - b (x v) i = (N:ℤ)*z := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      rw [Int.cast_sub,sub_eq_zero]
      exact congrFun he i
    choose z hz using h
    let y := b.symm z
    have hy : x u - x v = (N:ℤ) • y := by
      apply b.injective
      rw [map_sub,map_smul,show b y = z from b.apply_symm_apply _]
      exact funext hz
    have hy' : u.val - v.val = (N:ℤ) • y.val := congrArg Subtype.val hy
    refine ⟨⟨y.val,(box_finite _ _).mem_toFinset.mpr ⟨y.property,fun i => ?_⟩⟩,hy'⟩
    have hi := congrArg (fun z => |(z i:ℝ)|) hy'
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      abs_mul,abs_of_pos (show (0:ℝ)<N by exact_mod_cast hN)] at hi
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by exact_mod_cast hN)
    rw [←hi,show (N:ℝ) = 2*(m:ℝ) by unfold N;push_cast;rfl]
    exact (abs_sub _ _).trans (by linarith only [small u i,small v i])
  let g : S → S := fun u => (⟨u,rfl⟩ : ∃ v, F u = F v).choose
  have hg (u : S) : F u = F (g u) := (⟨u,rfl⟩ : ∃ v, F u = F v).choose_spec
  have eg {u v : S} (e : F u = F v) : g u = g v := by
    unfold g
    simp only [e]
  choose y hy using fun u => key u (g u) (hg u)
  have hinj : Function.Injective (fun u => (F u,y u)) := by
    intro u v huv
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj huv
    have h := hy u
    rw [eg h₁,h₂,←hy v,sub_left_inj] at h
    exact Subtype.ext h
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,←Set.ncard_coe_finset,
    ←Set.ncard_coe_finset] at hh
  simpa only [S,T,Set.Finite.coe_toFinset,Sharp.Grid,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    using hh

end Kernel
end Cyclic.Orders.NearFour.Exact
end
