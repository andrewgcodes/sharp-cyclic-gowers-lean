import OrdersOrderedExactFourNoise

/-! The first smoothing chooses a multiplier making the original
frequencies short. The second smoothing works in that coordinate, so
the lattice keeps an integral entry from which the frequency is read. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

namespace SlopeProof
open Sharp (Grid)
open Extract (spectrum arc_bound multiple_arc near)
open U3.Short (Inside box)
variable {m N J k : ℕ} [Fact (Nat.Prime p)]

def axis (a : ZMod p) : ZMod p →+ Grid p 1 where
  toFun x _ := a*x
  map_zero' := by funext; simp
  map_add' x y := by funext; simp [mul_add]

theorem multiplier {S : Finset (ZMod p)} (hp : 2^(J+3) < p)
    (hs : 0 ∈ S) (hc : (N • S).card ≤ 2^J) (hj : 1 ≤ J)
    (hm : 1001*J ≤ 2^m) (hl : J*(2^m * 2^m) ≤ N) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∀ v ∈ S, |((a*v).valMinAbs:ℝ)| ≤ p/(2:ℝ)^m := by
  obtain ⟨P,hP,hv⟩ := smooth (axis 1) hs hc hj hm hl
  have h : ∃ θ ∈ spectrum P, θ 0 ≠ 0 := by
    by_contra! h0
    have ht := arc_bound P hj hP univ (by
      intro θ hθ x _
      have hz : θ = 0 := funext fun i => by
        rw [Subsingleton.elim i 0];exact h0 θ hθ
      simp [hz,Sharp.char,Gowers.chi])
    apply hp.not_ge
    simpa only [card_univ,Grid,Fintype.card_fun,Fintype.card_fin,pow_one,ZMod.card] using ht
  obtain ⟨θ,hθ,h₀⟩ := h
  refine ⟨θ 0,h₀,fun v h => ?_⟩
  have hh := multiple_arc (n := m) (θ := θ) (x := axis 1 v)
    (fun j hj => near P hθ (hv v h j hj))
  simpa [Extract.dot,axis,Fin.sum_univ_one] using hh

theorem lattice {S : Finset (ZMod p)}
    (hp : 2^(J+3) < p) (hs : 0 ∈ S) (hc : (N • S).card ≤ 2^J) (hj : 1 ≤ J)
    (hm : 1001*J ≤ 2^m) (hl : J*(2^m * 2^m) ≤ N) (hm' : 5 ≤ m)
    (hsize : 32*k*2^(m/2) ≤ 2^m) (hbudget : J+3 < m/2*k) :
    ∃ (r : ℕ) (_ : r ≤ k) (W : Fin r → ℕ) (b : Fin r → ZMod p),
      (∏ i, (1+W i)) ≤ 2^(8*k^2 + J+3) ∧
      ∀ x ∈ S, ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ W i) ∧
        x = ∑ i, z i • b i := by
  obtain ⟨a,ha,hv⟩ := multiplier hp hs hc hj hm hl
  obtain ⟨P,hP,hz⟩ := smooth (axis a) hs hc hj hm hl
  let Ω := spectrum P
  let ρ := (p:ℝ)/(2:ℝ)^m
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ (p:ℝ)/32 := by
    apply div_le_div_of_nonneg_left hp'.le (by norm_num)
    exact (show (32:ℝ) = 2^5 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hm')
  let Λ := Submodule.span ℤ (box (Extract.valid Ω) ρ)
  have hsub : Λ ≤ Extract.valid Ω := Submodule.span_le.mpr fun _ hx => hx.1
  have hbox : box Λ ρ = box (Extract.valid Ω) ρ := Set.ext fun _ =>
    ⟨fun hx => ⟨hsub hx.1,hx.2⟩,fun hx => ⟨Submodule.subset_span hx,hx.2⟩⟩
  have hgen : Submodule.span ℤ (box Λ ρ) = Λ := by rw [hbox]
  have hcount := Extract.count P hj hP hsub
  have hdim := (Extract.rank_bound (NeZero.pos p) Λ hgen hcount hsize hbudget).le
  have hc' : (box Λ ρ).ncard ≤ 2^(J+3) := by
    refine (Set.ncard_le_ncard ?_ (U3.Short.box_finite Λ ((p:ℝ)/32))).trans hcount
    exact fun _ hx => ⟨hx.1,fun i => (hx.2 i).trans hρ'⟩
  obtain ⟨b,W,_,hw,hup⟩ := U3.Short.widths Λ ρ hρ
  let i₀ : Extract.Index Ω := .inl 0
  refine ⟨_,hdim,W,fun i => a⁻¹ * ((b i).val i₀ : ZMod p),?_,?_⟩
  · apply hw.trans
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hdim 2))) hc'
  intro x hx
  let z : Sharp.Z 1 := fun _ => (a*x).valMinAbs
  have he : Sharp.red p z = axis a x := funext fun _ => ZMod.coe_valMinAbs _
  have hinside := Extract.lift_short P z (n := m) (fun _ => hv x hx)
    (fun j hj => by rw [he];exact hz x hx j hj)
  let y : Λ := ⟨Extract.lift Ω z, Submodule.subset_span ⟨Extract.valid_lift _,hinside⟩⟩
  refine ⟨fun i => b.repr y i,fun i => ?_,?_⟩
  · have hh : Inside ((1:ℝ)*ρ) y.val := by rw [one_mul];exact hinside
    exact (hup 1 Nat.one_pos y (by rw [Nat.cast_one];exact hh) i).trans_eq (one_mul _)
  have hh := U3.Short.frequency_readout p b y i₀
  have he' : (y.val i₀ : ZMod p) = a*x := ZMod.coe_valMinAbs _
  rw [he'] at hh
  rw [show x = a⁻¹ * (a*x) from (inv_mul_cancel_left₀ ha x).symm]
  rw [hh,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by rw [zsmul_eq_mul,zsmul_eq_mul];ring)

end SlopeProof
end Cyclic.Orders.NearFour.Exact
end
