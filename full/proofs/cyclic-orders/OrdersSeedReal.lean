import OrdersSeedFactors

/-! At the original eighth power scale the real inverse
argument uses one active cubic and one quadratic. Their
widths are linear and quadratic respectively. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}


theorem real_charts (A : ℕ) (hA : 1 ≤ A) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      Glue.unit f → eps (A*t^8) ≤ U 4 (fun x => (f x:ℂ)) →
      ∃ g, Factors (J*(t^8)^2) (J*t^8) g ∧ eps (J*t^8) ≤ corr (fun x => (f x:ℂ)) g := by
  obtain ⟨B,hB,meas⟩ := measured_packet A hA
  obtain ⟨C,hC,prim⟩ := Cubic.primitive B hB
  let H := C^2+12*C
  obtain ⟨K,hK,quad⟩ := band_chart H (by unfold H; omega)
  let J := C+K
  refine ⟨J,by unfold J; omega,fun t ht => ?_⟩
  let n := t^8
  have hn : 2 ≤ n := ht.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  obtain ⟨P₁,h₁⟩ := meas t ht
  obtain ⟨P₂,h₂⟩ := prim t ht
  obtain ⟨P₃,h₃⟩ := quad n hn
  refine ⟨max P₁ (max P₂ P₃),?_⟩
  intro p _ hp f hf hu
  obtain ⟨hp₁,hp'⟩ := max_le_iff.mp hp
  obtain ⟨hp₂,hp₃⟩ := max_le_iff.mp hp'
  obtain ⟨m,r,γ,χ,Z,T,s₁,s₂,E,hr,hpkt⟩ := h₁ hp₁ f hf hu
  obtain ⟨d,hd,U,w,hw,hs⟩ := h₂ hp₂ hf hr hpkt
  have hn' : 4 ≤ C*n := hC.trans (Nat.le_mul_of_pos_right C (by omega))
  obtain ⟨g,a,P,hg,hbox,hbdd,hmass⟩ := Cubic.spectral_return hn' hf hw hs
  have hsize : d ≤ H*n^2 := by
    unfold n
    rw [← pow_mul]
    exact hd.trans (Nat.mul_le_mul (by unfold H; omega)
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have hh (x) (hx : x ∈ P) : InBox U (H*n) x := by
    obtain ⟨z,hz,he⟩ := hbox x hx
    exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (Nat.le_add_right ..))),he⟩
  have hle : 12*(C*n) ≤ H*n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (Nat.le_add_left ..)
  obtain ⟨v,hv,hc⟩ := h₃ hp₃ hsize _ U P hbdd hh ((eps_le hle).trans hmass)
  have hc' : C ≤ J := Nat.le_add_right ..
  have hk' : K ≤ J := Nat.le_add_left ..
  have hb := Nat.mul_le_mul_right n hk'
  refine ⟨fun x => conj (g (a+x)) * v x,
    ⟨g,v,a,hg.mono (Nat.mul_le_mul_right n hc'),hv.enlarge (Nat.mul_le_mul_right _ hk') hb,
      fun _ => rfl⟩,(eps_le hb).trans ?_⟩
  simpa only [corr,mul_assoc] using hc

#print axioms real_charts

end Cyclic.Orders.Joint.Seed
end
