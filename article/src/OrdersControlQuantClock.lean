import OrdersControlQuantDecoder

/-! The suspension clock detects the exact period, even after the
lattice conjugation needed to translate the test. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
set_option autoImplicit false
variable {N d : ℕ} {G : Model d} {F : Jet G → ℂ} {g : Jet G} {U : ℝ}

lemma tick_inv (G : Model d) (x : Jet G) : tick G ((H G).inv x) = -tick G x := by
  have h := tick_mul G ((H G).inv x) x
  rw [Model.inv_mul,tick_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma tick_conj (G : Model d) (a x : Jet G) : tick G (conjBy (H G) a x) = tick G x := by
  rw [conjBy,tick_mul,tick_mul,tick_inv]
  ring

lemma tick_pow (G : Model d) (x : Jet G) (n : ℕ) :
    tick G ((H G).pow x n) = n * tick G x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Model.pow_succ,tick_mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem clock_least (h : tick G g = 1/(N:ℝ)) (n : ℕ) (hn : 0 < n) (hn' : n < N) :
    ¬integral ((H G).pow g n) := by
  intro hi
  obtain ⟨z,hz⟩ := tick_int G hi
  rw [tick_pow,h,mul_one_div] at hz
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (hn.trans hn')
  have hp : (0:ℝ) < z := hz ▸ (show 0 < (n:ℝ)/N by positivity)
  have hs : (z:ℝ) < 1 := hz ▸ ((div_lt_one hN).mpr (Nat.cast_lt.mpr hn'))
  have : 0 < z := by exact_mod_cast hp
  have : z < 1 := by exact_mod_cast hs
  omega

namespace Quant

theorem translate_clock [NeZero N] (hu : 2 ≤ U) (hG : (H G).ChartBound U)
    (hF : (H G).Decoder 1 (U^decoderExp (H G).step) F)
    (hg : (H G).Linear N g) (ht : tick G g = 1/(N:ℝ)) (t : ZMod N) :
    ∃ g' F', (H G).Linear N g' ∧ tick G g' = 1/(N:ℝ) ∧
      (H G).Decoder 1 (U^totalExp (H G).step) F' ∧
      ∀ x : ZMod N, F' ((H G).orbit g' x) = F ((H G).orbit g (x-t)) := by
  obtain ⟨a,he,ha⟩ := (H G).fundamental ((H G).orbit g (-t))
  obtain ⟨u,hi,hau⟩ := Model.equiv_iff.mp he.symm
  refine ⟨_,_,conj_linear hg hi,(tick_conj G u g).trans ht,
    left_decoder hu hG hF ha.norm_le,fun x => ?_⟩
  have h : (H G).EquivMod ((H G).orbit g (x-t))
      ((H G).mul ((H G).orbit g (-t)) ((H G).orbit g x)) := by
    rw [sub_eq_neg_add,Model.orbit,Model.orbit,Model.orbit,← Model.pow_add,ZMod.val_add]
    exact hg.mod _
  rw [Model.orbit,conj_pow,conjBy,← Model.assoc,← Model.assoc,hau,
    hF.invariant _ _ ((H G).inv_integral hi)]
  exact (hF.eq h).symm

#print axioms clock_least
#print axioms translate_clock
end Quant
end Cyclic.Orders.Nil.Period
