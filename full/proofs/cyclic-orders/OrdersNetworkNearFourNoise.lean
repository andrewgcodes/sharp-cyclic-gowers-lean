import OrdersNetworkNearFourReveal
import OrdersNetworkNearFourIterate

/-! The finite noise conclusion before choosing the numerical scales.
All convolution powers up to the masking length are controlled by
the same law. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

variable [Nonempty I]

theorem noise (m r B R : ℕ) {d e : ℕ} (P : I → Fin d → G) (W : Fin e → G)
    {L J : ℝ} (hB : 1 ≤ B) (hL : 2 ≤ L) (he : 0 < ε)
    (ht : B^(2*m+4)*r ≤ 2^R)
    (hb : ((R:ℝ)+2)*(d+e) < (B:ℝ)*ε)
    (hfinal : (((R:ℝ)+2)*d+ε)/L^m + 6*ε ≤ 1/100000)
    (hJ : ((R:ℝ)+2)*e + L*(((R:ℝ)+2)*d+ε) ≤ J) :
    ∃ Z : Law G, (∀ j, 1 ≤ j → j ≤ B → (convPow Z j).H ≤ J) ∧
    99/100 ≤ Cube.pr (fun a : Fin (m+1) → I => ∀ v,
      (∀ i, joint (P (a i)) W r v) → v ∈ safe Z B) := by
  let T := B^(2*m)*(B*r)
  have hT : B*(B*(B*T)) ≤ 2^R := by
    rw [show B*(B*(B*T)) = B^(2*m+4)*r by unfold T;rw [pow_add];ring]
    exact ht
  obtain ⟨Z₀,Y,h,h₀,hY⟩ := seed hB hT hb he P W
  have hl : 0 < L := by linarith
  obtain ⟨Z,hZ,hs,hh⟩ := settle Y B hl he Z₀
  have hphi : phi Y Z₀ ≤ ((R:ℝ)+2)*d+ε := expect_le univ_nonempty (fun i _ => hY i)
  refine ⟨Z,fun j hj hj' => (hh j hj hj').trans
    ((add_le_add (h₀ j hj') (mul_le_mul_of_nonneg_left hphi hl.le)).trans hJ),?_⟩
  have hh' := h.iterate hZ hs hL hB (n:=B*r) (m:=m) le_rfl
  exact large (m:=m+1) (n:=r) h.add
    (hh'.trans ((add_le_add (div_le_div_of_nonneg_right hphi (by positivity)) le_rfl).trans hfinal))

#print axioms noise
end Mask
end Cyclic.Orders.NearFour
end
