import ControlPeriodDecoder

/-! Translating a periodic orbit without retaining a large group offset. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d N : ℕ} {G : Model d} {D L : ℝ} {F : Vec d → ℂ} {g : Vec d}

def conjugate (G : Model d) (u x : Vec d) := G.mul (G.mul u x) (G.inv u)

lemma conj_pow (u x : Vec d) (n : ℕ) :
    G.pow (conjugate G u x) n = conjugate G u (G.pow x n) := by
  induction n with
  | zero => simp [conjugate]
  | succ n ih =>
    rw [Model.pow_succ,ih,Model.pow_succ]
    simp only [conjugate,G.assoc,G.inv_mul_cancel]

lemma conj_linear (hg : G.Linear N g) {u : Vec d} (hu : integral u) :
    G.Linear N (conjugate G u g) := by
  rw [Model.Linear,conj_pow]
  exact G.mul_integral (G.mul_integral hu hg) (G.inv_integral hu)

lemma left_decoder (hc : G.Control D) (hD : 19 ≤ D) (hF : G.Decoder 1 L F) (hL : 1 ≤ L)
    {a : Vec d} (ha : ‖a‖ ≤ 1) :
    G.Decoder 1 (L * D^13) (fun x => F (G.mul a x)) := by
  have h : 2 ≤ D ^ 13 := (show (2:ℝ) ≤ D by linarith).trans (le_self_pow₀ hc.one (by decide))
  have h' := zero_le_one.trans hL
  refine G.decoder_of_small_steps (r := 1) (by positivity) ?_ (fun x => hF.1 _) ?_ ?_
  · rw [mul_one]
    exact (show (1:ℝ)+1 ≤ 2 by norm_num).trans
      (h.trans (le_mul_of_one_le_left (by positivity) hL))
  · intro x b hb
    exact (congrArg F (G.assoc a x b).symm).trans (hF.invariant _ _ hb)
  intro b x hb
  have h16 := ha.trans (by norm_num : (1:ℝ) ≤ 16)
  exact move hc hD hF h' a b a x h16 h16 hb.le (by linarith [norm_nonneg b])
    (by rw [sub_self,norm_zero]; positivity)

variable [NeZero N]

theorem translate (hc : G.Control D) (hD : 19 ≤ D) (hF : G.Decoder 1 L F) (hL : 1 ≤ L)
    (hg : G.Linear N g) (t : ZMod N) :
    ∃ g' F', G.Linear N g' ∧ G.Decoder 1 (L * D^13) F' ∧
      ∀ x : ZMod N, F' (G.orbit g' x) = F (G.orbit g (x-t)) := by
  obtain ⟨a,he,ha⟩ := G.fundamental (G.orbit g (-t))
  obtain ⟨u,hu,hau⟩ := Model.equiv_iff.mp he.symm
  refine ⟨_,_,conj_linear hg hu,left_decoder hc hD hF hL ha.norm_le,fun x => ?_⟩
  have h : G.EquivMod (G.orbit g (x-t)) (G.mul (G.orbit g (-t)) (G.orbit g x)) := by
    rw [sub_eq_neg_add,Model.orbit,Model.orbit,Model.orbit,← Model.pow_add,ZMod.val_add]
    exact hg.mod _
  rw [Model.orbit,conj_pow,conjugate,← G.assoc,← G.assoc,hau,hF.invariant _ _ (G.inv_integral hu)]
  exact (hF.eq h).symm

#print axioms conj_linear
#print axioms left_decoder
#print axioms translate
end Cyclic.Control.Period
