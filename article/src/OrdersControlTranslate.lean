import OrdersControlSmooth

/-! Translating a periodic linear sequence. Reducing the initial
point uses only a compact family of left translates, with the lattice
part absorbed into conjugation of the generator. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open scoped ContDiff
set_option autoImplicit false
variable {d N : ℕ} {G : Model d} {F : Vec d → ℂ} {L : ℝ} {g : Vec d}

def conjBy (G : Model d) (u x : Vec d) := G.mul (G.mul u x) (G.inv u)

lemma conj_pow (u x : Vec d) (n : ℕ) :
    G.pow (conjBy G u x) n = conjBy G u (G.pow x n) := by
  induction n with
  | zero => simp [conjBy]
  | succ n ih =>
    rw [Model.pow_succ,ih,Model.pow_succ]
    simp only [conjBy,G.assoc,G.inv_mul_cancel]

lemma conj_linear (hg : G.Linear N g) {u : Vec d} (hu : integral u) :
    G.Linear N (conjBy G u g) := by
  rw [Model.Linear,conj_pow]
  exact G.mul_integral (G.mul_integral hu hg) (G.inv_integral hu)

theorem left_bound (G : Model d) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Vec d → ℂ}, G.Decoder 1 L F → ∀ {a : Vec d}, ‖a‖ ≤ 1 →
      G.Decoder 1 C (fun x => F (G.mul a x)) := by
  have hc : ContDiff ℝ ∞ (fun z : Vec d × Vec d => conjBy G z.1 z.2) :=
    G.smooth_mul.comp (G.smooth_mul.prodMk (G.smooth_inv.comp contDiff_fst))
  obtain ⟨K,_,hk⟩ := small_bound hc (by intro a;simp [conjBy])
  refine ⟨max 2 (L*K),(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),?_⟩
  intro F hF a ha
  refine G.decoder_of_small_steps (r := 1)
    (le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _))
    (by rw [mul_one,one_add_one_eq_two];exact le_max_left _ _) (fun x => hF.1 _) ?_ ?_
  · intro x b hb
    exact (congrArg F (G.assoc a x b).symm).trans (hF.invariant _ _ hb)
  intro b x hb
  have h := (hF.step hL (conjBy G a b) (G.mul a x)).trans
    (mul_le_mul_of_nonneg_left (hk a ha b hb.le) hL)
  rw [conjBy,G.assoc,G.inv_mul_cancel,G.assoc,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem translate (G : Model d) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {F : Vec d → ℂ}, G.Decoder 1 L F →
      ∀ {g}, G.Linear N g → ∀ t : ZMod N,
        ∃ g' F', G.Linear N g' ∧ G.Decoder 1 C F' ∧
          ∀ x : ZMod N, F' (G.orbit g' x) = F (G.orbit g (x-t)) := by
  obtain ⟨C,hC,hl⟩ := left_bound G L hL
  refine ⟨C,hC,?_⟩
  intro N _ F hF g hg t
  obtain ⟨a,he,ha⟩ := G.fundamental (G.orbit g (-t))
  obtain ⟨u,hu,hau⟩ := Model.equiv_iff.mp he.symm
  refine ⟨_,_,conj_linear hg hu,hl hF ha.norm_le,fun x => ?_⟩
  have h : G.EquivMod (G.orbit g (x-t)) (G.mul (G.orbit g (-t)) (G.orbit g x)) := by
    rw [sub_eq_neg_add,Model.orbit,Model.orbit,Model.orbit,← Model.pow_add,ZMod.val_add]
    exact hg.mod _
  rw [Model.orbit,conj_pow,conjBy,← G.assoc,← G.assoc,hau,hF.invariant _ _ (G.inv_integral hu)]
  exact (hF.eq h).symm

#print axioms left_bound
#print axioms translate
end Cyclic.Orders.Nil.Period
