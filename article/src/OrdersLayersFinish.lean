import OrdersLayersIterate
import OrdersLayersLast
import OrdersApexPure
import OrdersApexFlat

/-! The terminal live model has a low-cost central kernel. After
the scalar cross cut the remaining flat factor is controlled by
the sharp torus bound. Every layer and the joint cost are charged
before reversing the partial operators. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
open Sharp (eps)
set_option autoImplicit false

namespace Layers
theorem Finish.last (k : ℕ) (hk : 2 ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) : Finish k k := by
  obtain ⟨a,_,cut⟩ := Slice.cut_from_mode_exact k hk h
  obtain ⟨b,_,flat⟩ := Flat.capture_exact (k+1) (by omega) (fun i hi hi' => h i hi (by omega))
  intro R hR
  let D := R+R+a*(3*R)^(k-1)+(R+R)
  let B := D+b*(3*R)^(k-1)
  let C := 2*B+2*R+b*(3*R)
  have hC : 1 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro n d hn G hs live F hf hm
  have hr := hn.trans (Nat.le_mul_of_pos_left n hR)
  have hp : 2 ≤ 3*(R*n) := by omega
  obtain ⟨K,hK,hc⟩ := live.centralizer
  obtain ⟨T,ht,ht',hcomm⟩ := live.recorded.comm_top hs hc
  obtain ⟨A⟩ := G.frame _ (G.top_layer_central hs)
  obtain ⟨χ,hχ⟩ := A.select_last (by omega) F hf hr hm
  obtain ⟨V,hv,hv',hcross⟩ := cut A χ F hp hf ht' hcomm hχ
  obtain ⟨J,hj,hj'⟩ := A.cross_cut χ hcomm hv hcross
  have hdim : finrank ℚ (VecQ d ⧸ J) ≤ D*n^(k-1) := by
    have ht'' := ht.trans (Nat.add_le_add_right hK _)
    refine (hj.trans (Nat.add_le_add (hv'.trans (Nat.add_le_add_right ht'' _)) ht'')).trans_eq ?_
    unfold D
    rw [← mul_assoc 3,mul_pow]
    ring
  obtain ⟨e,Q,hq,live',hz,⟨U,hu,hu'⟩,g,hg,he,back⟩ :=
    live.factor_last hs A χ hj' hdim F hf hχ
  obtain ⟨X⟩ := Q.frame _ hu
  obtain ⟨W,hw,hW,hd,T',ht,hi,hp'⟩ := flat X g hp hg he
  have hd' : finrank ℚ (VecQ e ⧸ W) ≤ B*n^(k-1) := by
    refine (hd.trans (Nat.add_le_add_right hu' _)).trans_eq ?_
    unfold B
    rw [show k+1-2 = k-1 by omega,← mul_assoc 3,mul_pow]
    ring
  have hR' : R ≤ C := by unfold C; omega
  have hBC : B ≤ C := by unfold C; omega
  have hcost := live'.last_cost hq hz (hu.mono hw) hd'
  have hpair : eps (C*n) ≤ ‖Q.pairing g T'‖ := by
    apply le_trans _ hp'
    apply eps_le
    rw [← mul_assoc 3,← mul_assoc b]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  exact back C ⟨W,hW,live'.last_profile hq hR' (hd'.trans (Nat.mul_le_mul_right _ hBC)),
    hcost.mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),T',ht,hi,hpair⟩

end Layers

theorem haar_bound_of_promotion (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j)
    (prom : ∀ l, 3 ≤ l → l ≤ k → ∀ R, SharpPromote l R) :
    HaarBoundExact k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk' : k = 1
    · subst k; exact haar_one_exact
    have h2 : 2 ≤ k := by omega
    have hp : ∀ R, SharpPromote k R := by
      by_cases h3 : 3 ≤ k
      · exact prom k h3 le_rfl
      intro R
      refine ⟨1,le_rfl,?_⟩
      intro j n B d hj hj'
      omega
    apply Layers.Finish.iterate h2 hp _ (Layers.Finish.last k h2 h)
    intro l hl hlk
    exact ih l hlk hl (fun j hj hj' => h j hj (by omega))
      (fun i hi hi' => prom i hi (by omega))

#print axioms Layers.Finish.last
#print axioms haar_bound_of_promotion
end Cyclic.Orders.Nil
end
