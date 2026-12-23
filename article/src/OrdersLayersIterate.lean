import OrdersLayersLive

/-! Descend backwards through the forward promotion loop. The target
of the paired quotient at stage j is exactly its j-th layer. -/
noncomputable section
namespace Cyclic.Orders.Nil.Layers
open Module
open Sharp (eps)
set_option autoImplicit false
variable {k j : ℕ}

theorem Finish.previous (hj : 3 ≤ j) (hk : j ≤ k)
    (prom : ∀ R, SharpPromote k R) (hstep : HaarBoundExact (k-1))
    (hlower : HaarBoundExact (j-1)) (hnext : Finish k j) : Finish k (j-1) := by
  intro R hR
  obtain ⟨a,ha,cut⟩ := prom R
  obtain ⟨b,_,lower⟩ := hlower
  let B := b*(a*R)^(j-2)
  obtain ⟨S,hS,op⟩ := reduce (k := k) (j := j) (P := 2*R)
    (by omega) (by omega) (by omega) hstep
  obtain ⟨C,hC,finish⟩ := hnext (R+R*B+S) (by omega)
  refine ⟨C+S,by omega,?_⟩
  intro n d hn G hs live F hf hm
  have hr := hn.trans (Nat.le_mul_of_pos_left n hR)
  have hl : HaarAtExact (j-1) (a*(R*n)) (fun i => b*(a*(R*n))^(j-1-i))
      (b*(a*(R*n))^(j-1-1)) (eps (b*(a*(R*n)))) :=
    lower (hr.trans (Nat.le_mul_of_pos_left _ ha))
  have hface : FaceLower j (a*(R*n)) (B*n^(j-2)) := by
    have h : FaceLower j (a*(R*n)) (b*(a*(R*n))^(j-1-1)) :=
      hl.face_lower (k := j) (by omega) (eps_pos _)
    rw [show b*(a*(R*n))^(j-1-1) = B*n^(j-2) by
      unfold B
      rw [show j-1-1 = j-2 by omega,← mul_assoc a,mul_pow,mul_assoc]] at h
    exact @h
  have hv : finrank ℚ (G.layerQ 2) ≤ R*(R*n)^(k-2) :=
    (live.dim 2 le_rfl (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hR) _))
  obtain ⟨e,H,hH,π,hc,_,_,hker,he,hprev,g,hg,hg',hpair⟩ :=
    cut hj hk hr hface G hs hv F hf hm
  rw [← mul_assoc] at hg'
  obtain ⟨t,Q,hQ,⟨ρ,hρ,hr'⟩,hd,_,q,hq,hq',back⟩ := op hn H hH g hg hg'
  have live' := live.advance hj hk π hc hker he hprev ρ hρ hr' hd
  have hq'' := (eps_le (Nat.mul_le_mul_right n (Nat.le_add_left S (R+R*B)))).trans hq'
  exact π.pull_exact hc hpair (back _ (finish hn Q hQ live' q hq hq''))

theorem Finish.start (hk : 2 ≤ k) (ih : HaarBoundExact (k-1)) (h : Finish k 2) :
    HaarBoundExact k := by
  obtain ⟨R,hR,op⟩ := reduce (k := k) (j := 2) (P := 1) hk le_rfl le_rfl ih
  obtain ⟨C,hC,finish⟩ := h R hR
  refine ⟨C+R,by omega,?_⟩
  intro n hn d G hs F hf hm
  obtain ⟨t,Q,hQ,_,hd,hc,b,hb,hb',back⟩ := op hn G hs F hf (by rwa [one_mul])
  exact back C (finish hn Q hQ (Live.two hd (hc rfl)) b hb hb')

theorem Finish.iterate (hk : 2 ≤ k)
    (prom : ∀ R, SharpPromote k R) (ih : ∀ l, 1 ≤ l → l < k → HaarBoundExact l)
    (h : Finish k k) : HaarBoundExact k := by
  have hprev := ih (k-1) (by omega) (by omega)
  apply Finish.start hk hprev
  suffices ∀ j, 2 ≤ j → j ≤ k → Finish k j from this 2 le_rfl hk
  intro j hj hj'
  revert hj
  induction hj' using Nat.decreasingInduction with
  | self => exact fun _ => h
  | of_succ i hi hn =>
    intro hj
    exact Finish.previous (j := i+1) (by omega) hi prom hprev
      (ih _ (by omega) (by omega)) (hn (by omega))

#print axioms Finish.previous
#print axioms Finish.iterate
end Cyclic.Orders.Nil.Layers
end
