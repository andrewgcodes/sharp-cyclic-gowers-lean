import OrdersForwardChoice
import OrdersBracketForward
import OrdersGowersVariable

/-! Descend one weight at a time. The cover and the exponent for
the bit bound are fixed before choosing the accuracy. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem forward_succ {k j a b : ℕ} (hk : 2 ≤ k) (hI : ForwardOne k (j+1) a b)
    (hII : ForwardII k (j+1) a b) (ih : Forward k j (a*(k-1)) b) :
    Forward k (j+1) a b := by
  have hcov : a ≤ a*(k-1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨u,hu,U⟩ := hI
  obtain ⟨v,hv,V⟩ := hII
  obtain ⟨c,hc,w,hw,W⟩ := ih
  let C := u*v*w+1
  refine ⟨c,hcov.trans hc,C,by unfold C;omega,?_⟩
  intro L hL
  have l1 := Nat.le_self_pow (show u ≠ 0 by omega) L
  have l2 := Nat.le_self_pow (show v ≠ 0 by omega) (L^u)
  have l3 := Nat.le_self_pow (show w ≠ 0 by omega) ((L^u)^v)
  obtain ⟨P,hP⟩ := U L hL
  obtain ⟨Q,hQ⟩ := V (L^u) (hL.trans l1)
  obtain ⟨R,hR⟩ := W ((L^u)^v) ((hL.trans l1).trans l2)
  refine ⟨max (max P Q) R,?_⟩
  intro p _ hp η hη hs g hg
  obtain ⟨hPQ,hpR⟩ := max_le_iff.mp hp
  obtain ⟨hpP,hpQ⟩ := max_le_iff.mp hPQ
  have hη₀ := (eps_pos L).le.trans hη
  have hu' : η ≤ u*η := le_mul_of_one_le_left hη₀ (by exact_mod_cast hu)
  have hv' : u*η ≤ v*(u*η) := le_mul_of_one_le_left (hη₀.trans hu') (by exact_mod_cast hv)
  have hw' : v*(u*η) ≤ w*(v*(u*η)) :=
    le_mul_of_one_le_left ((hη₀.trans hu').trans hv') (by exact_mod_cast hw)
  have hwC : w*(v*(u*η)) ≤ C*η := by
    unfold C
    push_cast
    nlinarith only [hη₀]
  have sw := hwC.trans hs
  have sv := hw'.trans sw
  have su := hv'.trans sv
  obtain ⟨T,hT,hg'⟩ := hP hpP hη su g hg
  let π := project p b hcov
  let ρ := project p b hc
  obtain ⟨Z,hZ,huZ⟩ := hQ hpQ ((eps_le l1).trans (hη.trans hu')) sv _ hg' hcov
  obtain ⟨Y,hY,U,hU,huY⟩ := hR hpR
    ((eps_le (l1.trans l2)).trans ((hη.trans hu').trans hv')) sw _ huZ
  have hh : ((L^u)^v)^w + ((L^u)^v)^w ≤ L^C := by
    unfold C
    rw [pow_succ,pow_mul,pow_mul,← mul_two]
    exact Nat.mul_le_mul_left _ hL
  refine ⟨fun x => Z (ρ x) + Y x,((hZ.comp ρ).add hY).mono ?_,
    fun x y => T (π (ρ x)) (π (ρ y)) + U x y,(hT.add_pull hU (π.comp ρ)).mono ?_,?_⟩
  · exact (Nat.add_le_add_right l3 _).trans hh
  · exact (Nat.add_le_add_right (l2.trans l3) _).trans hh
  · refine (Cube.pr_mono ?_).trans (huY.trans hwC)
    intro x hbad
    apply mt _ hbad
    intro ht
    simp only [π,ρ,project_trans] at ht ⊢
    linarith

#print axioms forward_succ
end Cyclic.Orders.Agreement
end
