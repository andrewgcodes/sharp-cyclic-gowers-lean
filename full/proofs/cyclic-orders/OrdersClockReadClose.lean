import OrdersClockReadQuad

/-! Use only the integer-period quotient. It requires
no separation of the period lattice or restrictions on the real
generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}



def unitMap (W : Vec d) : (Fin 1 → Vec d) →+ Space W ⊥ :=
  (step W ⊥).comp (AddMonoidHom.mk' (fun z : Fin 1 → Vec d => z 0) (fun _ _ => rfl))

lemma one (W : Vec d) {x : Space W ⊥} {R : ℝ} :
    Close (unitMap W) R x ↔ Close (step W ⊥) R x := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z 0,(norm_le_pi_norm z 0).trans hz,he⟩
  rintro ⟨z,hz,he⟩
  refine ⟨fun _ => z,?_,he⟩
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hz)).mpr (fun _ => hz)

theorem literal {x : ℝ} (hx : Close (step W ⊥) (2^k) (real W ⊥ x)) :
    IBox k W x := by
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨h,w,hw,hi⟩ := (Drift.equality (U:=W) (W:=⊥) z (x,0)).mp he
  have h₀ : w = 0 := hw
  change Coord.integral (z+w-0) at hi
  rw [h₀,add_zero,sub_zero] at hi
  obtain ⟨u,hu,hv⟩ := Menu.int_vector (x:=z) (n:=k) hi
    (fun i => (show |z i| ≤ ‖z‖ from norm_le_pi_norm z i).trans hz)
  refine ⟨u,hu,?_⟩
  change read W z = x at h
  rw [← h]
  change (∑ i, W i * z i) = _
  simp only [ev,zsmul_eq_mul,hv,mul_comm]

omit [NeZero m] in
theorem near (hn : 2 ≤ n) (h : Walks.Palette n (boxBalls e W) f) (p : ℕ) [NeZero p] :
    eps (48*n) ≤ pr (Scale.NearQuad (unitMap W) (2^(n+1+e)) (fun _ => True)
      (fun x : ZMod p => real W ⊥ (f (restrict m x)))) := by
  apply (eps_le (show 12*(n+1) ≤ 48*n by omega)).trans
  apply (quadruples n h p).trans
  apply Cube.pr_mono
  intro q hq
  refine ⟨⟨trivial,trivial,trivial,trivial⟩,(one W).mpr ?_⟩
  simpa only [alt4,Function.comp_apply,map_sub,map_add] using Drift.box_close hq ⊥

#print axioms literal
#print axioms near
end Cyclic.Orders.Joint.Digits
end
