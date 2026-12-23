import OrdersControlNearFourExtend

/-! Factor a stretched polynomial path and choose its generator and
translating lattice element before the readout. The same orbit works
for every decoder with the stated bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period Period.Quant
variable {d N p : ℕ} {G : Model d} {B U : ℝ}

lemma translate_uniform [NeZero N] (hu : 2 ≤ U) (hG : (Period.H G).ChartBound U)
    {g : Jet G} (hg : (Period.H G).Linear N g) (ht : tick G g = 1/(N:ℝ)) (t : ZMod N) :
    ∃ g', (Period.H G).Linear N g' ∧ tick G g' = 1/(N:ℝ) ∧
      ∀ {F}, (Period.H G).Decoder 1 (U^decoderExp (Period.H G).step) F →
        ∃ F', (Period.H G).Decoder 1 (U^totalExp (Period.H G).step) F' ∧
          ∀ x : ZMod N, F' ((Period.H G).orbit g' x) = F ((Period.H G).orbit g (x-t)) := by
  obtain ⟨a,he,ha⟩ := (Period.H G).fundamental ((Period.H G).orbit g (-t))
  obtain ⟨u,hi,hau⟩ := Model.equiv_iff.mp he.symm
  refine ⟨_,conj_linear hg hi,(tick_conj G u g).trans ht,fun {F} hF =>
    ⟨_,left_decoder hu hG hF ha.norm_le,fun x => ?_⟩⟩
  have h : (Period.H G).EquivMod ((Period.H G).orbit g (x-t))
      ((Period.H G).mul ((Period.H G).orbit g (-t)) ((Period.H G).orbit g x)) := by
    rw [sub_eq_neg_add,Model.orbit,Model.orbit,Model.orbit,← Model.pow_add,ZMod.val_add]
    exact hg.mod _
  rw [Model.orbit,conj_pow,conjBy,← Model.assoc,← Model.assoc,hau,
    hF.invariant _ _ ((Period.H G).inv_integral hi)]
  exact (hF.eq h).symm

theorem suspend_uniform (hs : G.step = 3) (hu : 2 ≤ U) (hG : G.ChartBound U)
    (hH : (Period.H G).ChartBound U) (hd : (dim G:ℝ) ≤ U)
    (hc : ∃ C ≤ U, CurveBound 3 C) (hb : 0 ≤ B) (hle : B ≤ U) :
    UniformBlock G (Period.H G) B (U^totalExp 3) := by
  intro N p _ _ u hu' t q
  obtain ⟨C,hC,hcurve⟩ := hc
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨w,hw,hwe⟩ := hu'.lift_zmod
  obtain ⟨v,hv,he⟩ := stretch hw N (N*q.val)
  obtain ⟨a,γ,ha,hγ,hi,hprod⟩ := hv.reduce
  obtain ⟨g,hg,ht,htrans⟩ := translate_uniform hu hH
    (flow_linear hγ hi) (tick_flow _ _ _) t
  refine ⟨g,hg,clock_least ht,?_⟩
  intro F hF
  have hh : (Period.H G).step = G.step := by rw [Period.step_eq,hs];decide
  have hr := decoder (show 1 ≤ G.step by omega) (show CurveBound G.step C by rw [hs];exact hcurve)
    hC hu hG hd hF hb hle Control.Period.circle_cut hG.one ha
  rw [← hh] at hr
  obtain ⟨F',hF',ht'⟩ := htrans hr
  rw [hh,hs] at hF'
  refine ⟨F',hF',fun x => ?_⟩
  have hfrac : ((x-t).val:ℝ)/N ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hN).mpr (Nat.cast_lt.mpr (x-t).val_lt)⟩
  rw [ht',flow_orbit hγ,readout_flow hγ hi hF _ _ hfrac,hprod,
    he _ (↑(x-t).val + (↑(N*q.val):ℤ)),hF.eq (hwe _),Gowers.pullTest,Gowers.atBlock]
  · simp only [Int.cast_natCast,← Nat.cast_add]
    rfl
  rw [mul_div_cancel₀ _ hN.ne',Int.cast_add,Int.cast_natCast,Int.cast_natCast]

def power := 1+(totalExp 3+(loss+5))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Pattern ι} {m : ℕ} [NeZero m]

theorem Budget.block (h : Budget P m U) (hp : ∃ i, P.wt i < 3) (hb : 0 ≤ B) (hle : B ≤ U) :
    UniformBlock (P.model m) (Target P m) B (U^power) := by
  have h₀ : UniformBlock (P.model m) (Source P m) B (U^totalExp 3) := suspend_uniform (P.step m) (by linarith [h.four]) h.base.chart h.jet.chart
    h.dimension h.curve hb hle
  intro N p _ _ u hu t q
  obtain ⟨g,hg,hmin,hread⟩ := h₀ hu t q
  refine ⟨_,(hom P m).linear hg,?_,?_⟩
  · obtain ⟨i,hi⟩ := hp
    intro l hl hn hmem
    rw [← Model.Hom.pow] at hmem
    exact hmin l hl hn ((h.retraction i hi).detects hmem)
  intro F hF
  obtain ⟨A,hA,he⟩ := hread hF
  obtain ⟨D,hD,hout⟩ := h.extend hp hA
  refine ⟨D,hD,fun x => ?_⟩
  rw [Model.orbit,← Model.Hom.pow,hout]
  exact he x

#print axioms suspend_uniform
#print axioms Budget.block
end Clock
end Cyclic.Orders.NearFour
end
