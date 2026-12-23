import OrdersSpreadCost

/-! Freeze one alternative in the first outstanding tag.
Capture that honest slice using the lower arity statement and put
its values into the new common error set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Spread
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}



set_option maxHeartbeats 2400000 in
theorem advance (hs : m+r=s) (h : Captures s N C) (ih : Peel (m+1) r N c) :
    ∃ b, 1 ≤ b ∧ Peel m (r+1) N b := by
  let J₀ := loss C
  let b := c*J₀+c*expense C+1
  refine ⟨b,by unfold b;omega,?_⟩
  intro n l d e a J hN hn hl hd he ha W P F g A hp hF hg hA hfit
  choose G hG using fun p => D_succ.mp (hg p)
  choose i hi using hG
  let R := fun (x : Shape m l × Shape r l) t => P x.1 (Fin.cons t x.2)
  obtain ⟨u,hu⟩ := Return.collide R (fun x v => i x.1 v)
    (hp.trans_eq (Completion.iso (turn m r (Cycle l)) _).symm)
  let T := fun (x : Shape m l × Shape r l) v => R x v ∧ R x u ∧ i x.1 v = i x.1 u
  let Q := fun p z => eps (8*n) ≤ pr (T (p,z))
  have hQ : eps (8*n) ≤ pr (Function.uncurry Q) := by
    have hh := Return.many T (by omega) hu
    rw [show 2*(2*(n+n)) = 8*n by omega] at hh
    exact hh
  let F₀ := fun p z => F p (Fin.cons u z)
  have h₀ : panel n ((boxBalls e W).near 1) (fun p z => P p (Fin.cons u z)) F₀ :=
    ⟨fun z => hF.1 _,fun p => (hF.2 p).slice u⟩
  have hsub (p z) (hz : Q p z) : P p (Fin.cons u z) := by
    obtain ⟨_,_,hh,_⟩ := Cube.pr_exists ((eps_pos _).trans_le hz)
    exact hh
  have hq : panel (8*n) ((boxBalls e W).near 1) Q F₀ :=
    h₀.mono (by omega) hsub (fun _ h => h)
  have hn' : n ≤ 8*n := by omega
  obtain ⟨Y,hY,hYpr⟩ := flat_capture h hs (hN.trans hn') (hn.trans hn')
    (hl.trans (Nat.pow_le_pow_left hn' _)) (hd.trans (Nat.pow_le_pow_left hn' _))
    (he.trans hn') hQ hq
  let P' := fun (p : Shape (m+1) l) z => T (Fin.tail p,z) (p 0) ∧
    Y (F₀ (Fin.tail p) z)
  let F' := fun (p : Shape (m+1) l) z => F (Fin.tail p) (Fin.cons (p 0) z)
  let g' := fun (p : Shape (m+1) l) =>
    (slice (g (Fin.tail p)) (p 0) - G (Fin.tail p) (i (Fin.tail p) (p 0))) -
    (slice (g (Fin.tail p)) u - G (Fin.tail p) (i (Fin.tail p) u))
  have hjn : J₀*n = C*(8*n) + 8*n := by unfold J₀ loss; ring
  have hp' : eps (J₀*n) ≤ pr (Function.uncurry P') := by
    rw [hjn,← Completion.iso (push m r (Cycle l))]
    refine join _ (fun x v => Function.uncurry P' (push m r (Cycle l) (x,v))) hYpr ?_
    rintro ⟨p,z⟩ ⟨hq',hy⟩
    apply hq'.trans (Cube.pr_mono ?_)
    intro v ht
    simpa only [push,Equiv.coe_fn_mk,Function.uncurry_apply_pair,P',Fin.tail_cons,Fin.cons_zero]
      using And.intro ht hy
  have hJ : n+n ≤ J₀*n := by rw [hjn];omega
  have hh : n ≤ J₀*n := by omega
  have hF' : panel (J₀*n) ((boxBalls e W).near 1) P' F' :=
    hF.move.mono hh (fun _ _ h => h.1.1) (fun _ h => h)
  have hg' : ∀ p, D r (J₀*n) (g' p) := fun p =>
    ((hi (Fin.tail p) (p 0)).sub (hi (Fin.tail p) u)).mono hJ
  let A' := combine (combine A (reverse A)) Y
  have hA' : Cost a (J+J+C*(8*n)^4) A' :=
    (hA.add hA.neg).add (hY.mono (ha.trans hn') le_rfl)
  have hw' (p z) (hpz : P' p z) : A' (F' p z - g' p z) := by
    obtain ⟨⟨h₁,h₂,h₃⟩,hy⟩ := hpz
    change i (Fin.tail p) (p 0) = i (Fin.tail p) u at h₃
    simp only [F',g',Pi.sub_apply,slice,h₃,sub_sub_sub_cancel_right]
    exact shifted (hfit _ _ h₁) (hfit _ _ h₂) hy
  obtain ⟨E,hE,hout⟩ := ih (hN.trans hh) (hn.trans hh)
    (hl.trans (Nat.pow_le_pow_left hh _)) (hd.trans (Nat.pow_le_pow_left hh _))
    (he.trans hh) (ha.trans hh) W P' F' g' A' hp' hF' hg' hA' hw'
  have hcost := (price C c J n).trans (Nat.mul_le_mul_right _
    (show c*expense C ≤ b by unfold b;omega))
  refine ⟨E,hE.mono le_rfl hcost,?_⟩
  rw [← mul_assoc] at hout
  apply (eps_le (Nat.mul_le_mul_right n (show c*J₀ ≤ b by unfold b;omega))).trans
  apply hout.trans
  rw [← Completion.iso (push m r (Cycle l)),← Completion.iso (turn m r (Cycle l))]
  apply pr_mono
  rintro ⟨⟨p,z⟩,v⟩ hx
  simp only [push,turn,Equiv.coe_fn_mk,P',F',Fin.tail_cons,Fin.cons_zero] at hx ⊢
  exact ⟨hx.1.1.1,hx.2⟩

#print axioms advance
end Cyclic.Orders.Joint.Spread
end
