import OrdersNearDefs
import OrdersDenom

/-! All-slot whitening. We take a common basis for the centered scalar
probes of all vertices. Their Boolean coefficients may be centered
before or after taking a scalar probe. This preserves the degree on
the support of the law even when the means are irrational. -/

noncomputable section
namespace Cyclic.Orders.Near
open Finset Whitening
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {d k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

theorem low_center {Ω : Type} [Fintype Ω] (ν : Law Ω) (Y : Ω → Word d → V)
    (h : ∀ ω, 0 < ν.mass ω → low k (Y ω)) (p : V →ₗ[ℚ] ℝ)
    (ω : Ω) (hω : 0 < ν.mass ω) :
    low k (fun i => p (Y ω i) - ν.avg (fun x => p (Y x i))) := by
  unfold low at h
  choose! c hc he using h
  refine ⟨fun s => p (c ω s) - ν.avg (fun x => p (c x s)),?_,?_⟩
  · intro s hs
    dsimp only
    rw [hc ω hω s hs,map_zero]
    have hz : ν.avg (fun x => p (c x s)) = ν.avg (fun _ => 0) :=
      ν.avg_congr fun x hx => by rw [hc x hx s hs,map_zero]
    rw [hz,ν.avg_const,sub_zero]
  intro w
  have hav : ν.avg (fun x => p (Y x w)) = ν.avg (fun x => ∑ s ∈ w.powerset, p (c x s)) :=
    ν.avg_congr fun x hx => by rw [he x hx w,map_sum]
  dsimp only
  rw [he ω hω w,map_sum,hav,sum_sub_distrib]
  congr 1
  simp only [Law.avg,mul_sum]
  exact sum_comm

theorem whiten_all (ν : Law (Params d H)) (A : H → Prop) (q : H → V)
    (hs : Supported ν (full (k+1) A q)) :
    ∃ R : ℕ, ∃ Z : Word d → H → WhiteSpace R,
      (∀ v, ‖v‖ = 1 → (𝔼 i, ν.avg (fun ω => ⟪v,Z i (slot i ω)⟫^2)) = 1) ∧
      (𝔼 i, ν.avg (fun ω => ‖Z i (slot i ω)‖^2)) = (R:ℝ) ∧
      (∀ v ω, 0 < ν.mass ω → low (k+1) (fun i => ⟪v,Z i (slot i ω)⟫)) ∧
      (∀ i, On q (fun x => 0 < (ν.map (slot i)).mass x) (R+1)) := by
  let m := Fintype.card (Word d)
  let e : Word d ≃ Fin m := Fintype.equivFin _
  let X : Fin m → Params d H → H := fun j => slot (e.symm j)
  let R := width ν X q
  obtain ⟨φ,hφ⟩ := normalized_probes ν X q
  let Z := centered φ ν X q
  have hp := probe_eq ν X q φ hφ
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx (i : Word d) : X (e i) = slot i := by simp only [X,Equiv.symm_apply_apply]
  have reindex (f : Fin m → H → ℝ) :
      (𝔼 i : Word d, ν.avg (fun ω => f (e i) (slot i ω))) =
        (∑ j, ν.avg (fun ω => f j (X j ω))) / (m:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => by rw [hx]
  refine ⟨R,fun i => Z (e i),?_,?_,?_,?_⟩
  · intro v hv
    exact (reindex (fun j x => ⟪v,Z j x⟫^2)).trans
      (by rw [show (∑ j, ν.avg (fun ω => ⟪v,Z j (X j ω)⟫^2)) = (m:ℝ) from hp v hv,div_self hm])
  · exact (reindex (fun j x => ‖Z j x‖^2)).trans
      (by rw [trace_eq ν X Z hp,mul_comm,mul_div_cancel_right₀ _ hm])
  · intro v ω hω
    simp only [Z,inner_centered,meanAt,LinearMap.coe_mk,AddHom.coe_mk,hx]
    exact low_center ν (fun x i => q (slot i x))
      (fun x h => (hs x h).2) (combined φ v) ω hω
  · intro i
    simpa only [hx] using support_dual ν X q (e i)

#print axioms low_center
#print axioms whiten_all
end Cyclic.Orders.Near
end
