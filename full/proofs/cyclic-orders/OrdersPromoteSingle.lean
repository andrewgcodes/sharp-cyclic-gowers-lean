import OrdersPromoteTruncate
import OrdersPromotePair
import OrdersPeel

/-! The base of the face recursion uses the lower theorem only at arity j. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset
open Sharp (eps)
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d j n B : ℕ} (G : Model d)

lemma shifted_cancel (e : Vec d) (f A : G.Readout)
    (hA : ∀ x, A (G.leftAction e x) = A x) :
    G.pairing (fun x => (f (G.leftAction e x) - f x) / 2) A = 0 := by
  have hm := G.haar_invariant e
  have hc := f.continuous.mul (Complex.continuous_conj.comp A.continuous)
  have hi : Integrable (fun x => f x * conj (A x)) G.haar :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := (integral_map (μ := G.haar) hm.measurable.aemeasurable hc.aestronglyMeasurable).symm
  rw [hm.map_eq] at he
  have hi' := hm.integrable_comp_of_integrable hi
  simp only [Pi.mul_apply,Function.comp_def,hA] at he hi'
  unfold pairing
  simp only [div_mul_eq_mul_div,sub_mul,integral_div,integral_sub hi' hi,he,sub_self,zero_div]

theorem shifted_mean (hj : 3 ≤ j) (hk : j-1 ≤ G.step) (ih : FaceLower j (n*2^j) B)
    {e : Vec d} (he : G.log e ∈ realSpace (G.faceSpace j B))
    (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖G.meanCube j (fun x => f (G.leftAction e x) - f x)‖ ≤ (2*eps n)^(2^j:ℕ) := by
  let F : G.Readout := ⟨fun x => (f (G.leftAction e x) - f x) / 2,
    ((f.continuous.comp (G.continuous_leftAction e)).sub f.continuous).div_const _⟩
  have hF (x) : ‖F x‖ ≤ 1 := by
    change ‖(_ - _) / (2:ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_ofNat,div_le_one (by norm_num)]
    exact (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))
  have hsmall : ‖G.meanCube j F‖ ≤ eps (n*2^j) := by
    by_contra! h
    obtain ⟨m,H,hs,π,hπ,hker,g,hg,hmean,hpair⟩ := G.truncate_average (j-1) hk F hF
    rw [show j-1+1=j by omega] at hmean
    obtain ⟨W,_,hW,A,hA,ha⟩ := ih H hs g hg (h.le.trans_eq (congrArg norm hmean))
    have hsub : H.layerQ j ≤ W := by
      rw [show j=H.step+1 by omega,H.layerQ_end]
      exact bot_le
    have hx := Sharp.Vertical.realSpace_mono (G.faceSpace_natural
      _ (π.logQ_logMul hπ.cont) (fun i => Submodule.map_le_iff_le_comap.mp
        (π.layers_le hπ.cont i)) j B) he
    rw [π.mem_comap_iff] at hx
    have hi (x) : A (π.induced (G.leftAction e x)) = A (π.induced x) := by
      rw [π.induced_action]
      exact hA _ (Sharp.Vertical.realSpace_mono (faceSpace_le_joint hW hsub) hx) _
    apply ha
    rw [hpair]
    exact G.shifted_cancel e f (A.comp ⟨_,π.continuous_induced hπ.cont⟩) hi
  have hscale (x) : f (G.leftAction e x) - f x = (2:ℂ) * F x := by
    simp only [F,ContinuousMap.coe_mk]; ring
  have ht (r : ℕ) : Gowers.twist r (2 : ℂ) = 2 := by simp [Gowers.twist,map_ofNat]
  have hp : G.meanCube j (fun x => f (G.leftAction e x) - f x) =
      (2:ℂ)^(2^j:ℕ) * G.meanCube j F := by
    simp only [meanCube,mixed,productAt,hscale,Gowers.twist_mul,ht,prod_mul_distrib,prod_const,
      card_univ,Coord.Vertex,Fintype.card_finset,Fintype.card_fin,integral_const_mul]
  rw [hp,norm_mul,norm_pow,Complex.norm_ofNat,mul_pow,← eps_pow]
  exact mul_le_mul_of_nonneg_left hsmall (by positivity)

theorem mixed_single (hj : 3 ≤ j) (hk : j-1 ≤ G.step) (ih : FaceLower j (n*2^j) B)
    {e : Vec d} (he : G.log e ∈ realSpace (G.faceSpace j B))
    (s t : Vertex j) (hst : Disjoint s t) (hcard : s.card + t.card = j)
    {F : Vertex j → G.Space → ℂ} (hc : ∀ w, Continuous (F w)) (hf : ∀ w x, ‖F w x‖ ≤ 1) :
    ‖G.mixed j (fun w x => F w (G.leftAction (face s t e w) x)) - G.mixed j F‖ ≤ 2*eps n := by
  apply G.mixed_one_change s _ _ (fun w => (hc w).comp (G.continuous_leftAction _))
    hc (fun w _ => hf w _) _ (mul_nonneg (by norm_num) (eps_pos _).le)
  · simp only [face,subset_refl,hst.symm,and_self,if_true]
    exact G.shifted_mean hj hk ih he ⟨_,hc s⟩ (hf s)
  intro w hw
  have hn : ¬(s ⊆ w ∧ Disjoint t w) := by
    rintro ⟨hs,ht⟩
    have h := card_le_univ (t ∪ w)
    rw [card_union_of_disjoint ht,Fintype.card_fin] at h
    exact hw (eq_of_subset_of_card_le hs (by omega)).symm
  funext y
  simp [face,hn]

#print axioms mixed_single
end Cyclic.Orders.Nil.Model
end
