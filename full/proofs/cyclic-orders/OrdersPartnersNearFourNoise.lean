import OrdersPartnersNearFourIteration
import OrdersBracketNearFourParameter

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

lemma half_budget (p : Law ω) (f : ω → ℝ) (hf : ∀ i, 0 ≤ f i) (B : ℝ) (hb : 0 < B)
    (h : 2*p.avg f ≤ B) : 1/2 ≤ p.probability (fun w => f w ≤ B) := by
  have h' : B * p.probability (fun w => ¬ f w ≤ B) ≤ p.avg f := by
    rw [Law.probability,← avg_smul]
    apply avg_mono
    intro i _
    split
    next hi => simpa only [mul_one] using (le_of_not_ge hi)
    rw [mul_zero]
    exact hf _
  rw [p.prob_not] at h'
  apply le_of_mul_le_mul_left _ hb
  linarith only [h,h']

lemma last {μ : Law ι} {U : ι → Law G} {s : ℕ} {N Z : Law G} {L : ℝ}
    (h : State μ U Z L s 1) (hL : 2 ≤ L) (hd : N.rd Z ≤ L) :
    ∃ F : Law ι, F.dominated id μ ∧ F.KL μ ≤ 64000000*L*2^s ∧
      1/2 ≤ F.probability (fun i => N.cost (sym (U i)) ≤ 64000000*L) := by
  have hL' : 0 ≤ L := by linarith
  unfold State at h
  simp only [convPow_one] at h
  obtain ⟨F,hF,hk,hc⟩ := h.mixture
  refine ⟨F,hF,hk.trans ((budgetD_le (show 0 ≤ 64*L by positivity) s).trans_eq (by ring)),?_⟩
  refine half_budget _ _ (fun _ => cost_nonneg _ _) _ (by positivity) ?_
  have hh := F.avg_mono (fun i _ => N.comparison Z (sym (U i)))
  rw [avg_add,avg_const] at hh
  linarith only [hh,hc,hd,hL,budgetJ_le hL' s]

theorem noise : Noise := by
  intro b hb
  refine ⟨64000000 * 20000 * b,by omega,?_⟩
  intro A hA
  obtain ⟨n₀,h₀⟩ := parameters A hA
  refine ⟨n₀,?_⟩
  intro n hn hN
  obtain ⟨s,q,hl,hq,hg,hs,hr⟩ := h₀ n hn hN
  refine ⟨2^s,(q^8)^s,hl,hr,?_⟩
  intro G I _ _ _ hcard p N V hR hμ
  let L := 20000*((b:ℝ)*n)
  have hpos : (1:ℝ) ≤ (b:ℝ)*n := by
    exact_mod_cast (show 1 ≤ b*n from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hL : 2 ≤ L := by unfold L; linarith
  obtain ⟨X,Y,h⟩ := N.optimum_exists
  obtain ⟨hxy,hz⟩ := Mix.comparison X Y N h
  have hd : N.rd (X.dif X) ≤ L := by unfold L; linarith only [hR,hz,hpos]
  have hu : (X.dif X).supply L := Mix.supplier X Y N h L
    (by unfold L; linarith only [hR,hxy,hpos])
  have hb₀ : (b:ℝ)*n ≤ L := by unfold L; linarith only [hpos]
  have hseed := seed (r := (q^8)^s) p V N _ L hu hd (hR.trans hb₀) (hμ.trans hb₀)
  obtain ⟨Ω,inst,ν,W,R,hB,hW,hf⟩ := iterate (q := (q:ℝ)) (r := q^8) hu hL
    (by exact_mod_cast hq) (hcard.trans (by exact_mod_cast hg)) (by push_cast; exact le_rfl)
    s (by exact_mod_cast hs) 1 (by rw [mul_one]; exact hseed)
  obtain ⟨F,hF,hkl,hcost⟩ := last hW hL hd
  refine ⟨Ω,inst,ν,F,R,sym ∘ W,hB,hF,hkl.trans_eq ?_,?_,hf⟩
  · unfold L
    push_cast
    ring
  · rw [show (((64000000 * 20000 * b:ℕ):ℝ) * n) = 64000000*L by
          unfold L; push_cast; ring]
    exact hcost

#print axioms noise

end Cyclic.Orders.NearFour.Kernel
end
