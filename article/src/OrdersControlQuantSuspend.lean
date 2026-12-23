import OrdersControlQuantClock
import OrdersControlQuantScale
import OrdersLayersQuant

/-!
# Uniform quantitative period change

All radii and exponents are chosen before the period, the model and
the polynomial coefficients. The same real clock controls every
translated orbit and certifies its least period.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Cyclic.Control.Period (Cut)
set_option autoImplicit false
open Quant

theorem quant_suspend (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ G : Model d,
      G.step = k → G.ChartBound ((2:ℝ)^B) →
      dim G ≤ 1+k*d ∧ (H G).step = k ∧ (H G).ChartBound ((2:ℝ)^(B^c)) ∧
      ∀ {N : ℕ} [NeZero N] {u : ℤ → Vec d}, G.Curve u →
        ∀ {L : ℝ} {F}, G.Decoder 1 L F → 0 ≤ L → L ≤ (2:ℝ)^B →
        ∀ {R : ℝ} {ρ}, Cut R ρ → R ≤ (2:ℝ)^B → ∀ (t : ZMod N) (m : ℕ),
          ∃ g F', (H G).Linear N g ∧ tick G g = 1/(N:ℝ) ∧
            (∀ n : ℕ, 0 < n → n < N → ¬integral ((H G).pow g n)) ∧
            (H G).Decoder 1 ((2:ℝ)^(B^c)) F' ∧
            ∀ x : ZMod N, F' ((H G).orbit g x) =
              (ρ ((x-t).val/N) : ℂ) * F (u (↑(x-t).val + (m:ℤ))) := by
  obtain ⟨b,C,hb,hC,hprep⟩ := prepare k hk (Raw.chartBound_of_unit k hk)
  refine ⟨b+totalExp k,by omega,?_⟩
  intro d B hB hd G hs hG
  obtain ⟨hc,hD,hH⟩ := hprep hB hd G hs hG
  have hU := cap_two hB b
  have hB' := bits_le_cap hB hb
  have hs' : (H G).step = k := by rw [Period.step_eq,hs,max_eq_right hk]
  refine ⟨by simpa only [hs] using dim_bound G,hs',
    hH.mono (cap_mono hB (Nat.le_add_right b _)),?_⟩
  intro N _ u hu L F hF hL hL' R ρ hρ hR t m
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨p,hp,he⟩ := stretch hu N m
  obtain ⟨a,γ,ha,hγ,hi,hprod⟩ := hp.reduce
  have hread := decoder (show 1 ≤ G.step from hs.symm ▸ hk) (show CurveBound G.step C by
    rw [hs];exact hC) hc hU (hG.mono hB') hD hF hL (hL'.trans hB') hρ (hR.trans hB') ha
  rw [hs,← hs'] at hread
  obtain ⟨g,F',hg,htick,hF',htrans⟩ := translate_clock hU hH hread
    (flow_linear hγ hi) (tick_flow _ _ _) t
  rw [hs'] at hF'
  refine ⟨g,F',hg,htick,clock_least htick,weaken hF' (absorb_pow hB b _),fun x => ?_⟩
  have hfrac : ((x-t).val:ℝ)/N ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hN).mpr (Nat.cast_lt.mpr (x-t).val_lt)⟩
  rw [htrans,flow_orbit hγ,readout_flow hγ hi hF _ _ hfrac,hprod,he _ (↑(x-t).val + (m:ℤ))]
  rw [mul_div_cancel₀ _ hN.ne',Int.cast_add,Int.cast_natCast,Int.cast_natCast]

#print axioms quant_suspend
end Cyclic.Orders.Nil.Period
