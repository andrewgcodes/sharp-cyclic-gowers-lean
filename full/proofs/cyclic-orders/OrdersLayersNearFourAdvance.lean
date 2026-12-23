import OrdersLayersNearFourInput
import OrdersLayersNearFourRates

/-! Select a frequency graph for the current test, then use one
progression common to all fibres. The test remains bounded and stable
even on fibres discarded from the lower bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Sweep
open Finset Gowers Gowers.Glue
open Sharp (eps)
set_option autoImplicit false
variable {p d b A C t m n : ℕ} {D : Geometry}

theorem sampled_step [Fact (Nat.Prime p)] {i : Fin (d+1)} {ρ : DistFn p (d+1)}
    {U : X p d → Prop} {ξ : X p d → ZMod p} {R L : ℝ}
    (h : CandidateAxis m R L i ρ ξ U) (ht : length m n ≤ p)
    {f : ZMod p → ℝ} {g : X p (d+1) → ℝ} (hg : unit g)
    (hs : ∀ a, U a → (eps n)^2/16 ≤ freqMass f a (ξ a) ∧
      eps n/2 ≤ coeff (g ∘ axis i a) (ξ a)) :
    ∃ (w : Seed p) (q : X p (d+1) → ℝ), unit q ∧
      Stable ⟨i,ρ,length m n,w.1,w.2⟩ (Selector.sensitivity m (eps n)*L) g q ∧
      Cube.pr U*(1/2)*gain (eps n) m ≤ ip (S f) q := by
  obtain ⟨hR,hL,F,hw,hm⟩ := h
  let ok := fun (a : X p d) (w : Seed p) => Selector.Adequate (eps n)
    (g ∘ axis i a) (fun j => phi ((F a).α j)) (site (T := length m n) w)
  have hok (a) : 3/4 ≤ Cube.pr (ok a) :=
    adequate_three_quarters (g := g ∘ axis i a) (φ := fun j => phi ((F a).α j))
      (fun _ => hg _) (fun _ _ => phi_bound _ _) (F a).card ht
  obtain ⟨w,hgood'⟩ := common_seed U ok hok
  have hgood := (mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ)/2 ≤ 3/4)
    (Cube.pr_range U).1).trans hgood'
  let z := site (T := length m n) w
  have hp := eps_pos n
  have hu : eps n ≤ 1 := by simpa [eps] using eps_le (Nat.zero_le n)
  refine ⟨w,step i F R (eps n) z g,step_unit z,
    step_stable (F := F) hp hu hR hL hg w (fun a a' z y y' => hm a a' z y y'),?_⟩
  exact (mul_le_mul_of_nonneg_right hgood (by unfold gain; positivity)).trans
    (step_ip (F := F) hp hu hR hg z U ξ hw hs)

theorem advance (hb : 1 ≤ b) (hmono : MonotoneGeometry D) (hin : AxisInput b D) :
    Advance b D := by
  intro A hA
  obtain ⟨C,hC,choice⟩ := hin (2*A+4) (by omega)
  have hj : C ≤ rateCost A C := by unfold rateCost; omega
  refine ⟨rateCost A C,hC.trans hj,?_⟩
  intro t ht
  have hn : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  obtain ⟨P,hP⟩ := choice t ht
  refine ⟨max P (2^(rateCost A C*t^(2*b+1))),?_⟩
  intro p d hp hlarge hd hd' f g hf hg hcorr i
  obtain ⟨E,ξ,hE,hξ⟩ := choose_graph i hf hg (eps_pos _) hcorr
  obtain ⟨hfst,hsnd⟩ := mass_floor (A := A) hn
  obtain ⟨U,ρ,m,R,L,hU,hu,hρ,hm,hl,hdsc⟩ :=
    hP ((le_max_left _ _).trans hlarge) hd hd' i f hf E ξ (hsnd.trans hE)
      (fun a ha => hfst.trans (hξ a ha).1)
  have hlen := length_le (A := A) ht hm
  obtain ⟨w,q,hq,hst,hgain⟩ := sampled_step hdsc
    (hlen.trans ((le_max_right _ _).trans hlarge)) hg (f := f) (fun a ha => hξ a (hU a ha))
  have hbits := bits_le ht hb hm
  refine ⟨⟨i,ρ,length m (A*t^b),w.1,w.2⟩,q,rfl,hmono hρ hj,NeZero.pos _,hlen,hq,?_,?_⟩
  · intro x y δ ε hδ hε hcurrent hsites hchild
    exact (hst x y δ ε hδ hε hcurrent hsites hchild).trans
      (mul_le_mul_of_nonneg_right (lip_le (A := A) hn hbits hl) (add_nonneg hδ hε))
  refine (gain_le hn hbits).trans (le_trans ?_ hgain)
  have hh := eps_pos (A*t^b)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num))
    (by unfold gain; positivity)

#print axioms sampled_step
#print axioms advance
end Cyclic.Orders.NearFour.Sweep
end
