import OrdersNetworkExactFourIncrement

/-! For a mixture of posterior laws use the original balanced walk
as a common background. Concavity applies before taking the entropy
bound, so no doubling estimate on the posterior supports is used. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G] {μ : Law ω} {X : ω → G} {L : ℝ}

lemma cost_total (P : Law ω) (X : ω → G) (hi : Function.Injective X) (k : ℕ) :
    (full P X (k+1)).cost (P.map X) * 2^k ≤ (full P X (k+1)).H - P.H := by
  apply le_trans _ (first_cost P X hi k)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [full_rest]
  exact Law.diminish _ _ _

variable {I : Type} [Fintype I] (ρ : Law I) (P : I → Law ω)
omit [AddCommGroup G] in
lemma mix_map (f : ω → G) :
    ρ.bind (fun i => (P i).map f) = (ρ.bind P).map f := by
  apply Law.avg_ext
  intro g
  simp only [Law.avg_bind,Law.avg_map]

lemma average_walk (h : Initial μ X L) (hb : ρ.bind P = μ) (k : ℕ) :
    ρ.avg (fun i => (full (P i) X (k+1)).H) ≤
      Real.log (Fintype.card ω) + (51/50)^(k+1)*(600*L) := by
  let V := full μ X (k+1)
  have hm := ρ.cost_mix V (fun i => (P i).map X)
  rw [mix_map,hb] at hm
  have hl := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℝ)*2^k by positivity)
  have ha := ρ.avg_mono (fun i _ => walk_against (P i) X V (opp_full μ X k) k)
  rw [Law.avg_add,Law.avg_const,Law.avg_smul] at ha
  have he : V.cost (μ.map X) * 2^k ≤ V.H - μ.H := cost_total μ X h.injective k
  have hh : V.H ≤ μ.H + (51/50)^(k+1)*(200*L) := h.slow _
  linarith only [ha,hl,he,hh,μ.H_card]

def deficit (ν : Law ω) : ℝ := Real.log (Fintype.card ω) - ν.H
lemma deficit_nonneg (ν : Law ω) : 0 ≤ deficit ν := sub_nonneg.mpr ν.H_card

omit [AddCommGroup G] in
lemma bit (p : Law ω) (a : ω → G) (b : ω → Bool)
    {U : Type} [Fintype U] (f : ω → U) :
    p.ent f - p.cond f (fun i => (a i,b i)) ≤ p.MI f a + 1 := by
  have he := p.ent_le (X:=fun i => (f i,(a i,b i))) (Y:=fun i => (f i,a i))
    (fun i j h => congrArg (fun v => (v.1,v.2.1)) h)
  have hb := p.ent_card b
  rw [Fintype.card_bool,Nat.cast_ofNat] at hb
  have hs := p.subadd a b
  unfold Law.cond Law.MI
  unfold pair at *
  linarith only [he,hb,hs,Metric.Record.log2_hi]

lemma one_drop (ν : Law ω) (X : ω → G) (hi : Function.Injective X) (k : ℕ)
    (b : Tree ω (k+1) → Bool) :
    let Q := powerLaw ν (k+1)
    let f := first (ω:=ω) (k+1)
    let o := fun i => (walk X (k+1) i,b i)
    (Q.map o).avg (fun z => deficit ((Q.post o z).map f)) ≤
      deficit ν + ((full ν X (k+1)).H - ν.H)/2^k + 1 := by
  intro Q f o
  simp only [deficit,Law.avg_sub,Law.avg_const]
  have hh : (Q.map o).avg (fun z => ((Q.post o z).map f).H) = Q.cond f o :=
    (Q.chain f o).symm
  rw [hh]
  have he : Q.ent f = ν.H := congrArg Law.H (first_law ν _)
  have hv : Q.ent f - Q.cond f o ≤ Q.MI f (walk X (k+1)) + 1 := bit _ _ b _
  have hl : Q.MI f (walk X (k+1)) ≤ ((full ν X (k+1)).H - ν.H)/2^k :=
    (le_div_iff₀ (by positivity)).mpr (first_drop ν X hi k)
  linarith

#print axioms average_walk
#print axioms one_drop
end Retain
end Cyclic.Orders.NearFour.Exact
end
