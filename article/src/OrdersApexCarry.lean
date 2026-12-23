import OrdersApexCarryMonomial
import OrdersUnitsOrbit

/-! Apply the carry identity to every binomial term of the normalized
readout, then to the entire retained family. The same cover, primitive
and lower list work for every valid cube and every allowed coefficient
array on it. No additional exceptional cubes are discarded. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Nil Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Carry
variable {k e : ℕ}

theorem single (he : 1 ≤ e) (hek : e+1 < k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p a b : ℕ} [Fact (Nat.Prime p)], k < p →
      ∀ {ρ : Domain p (a*(k-1)) b →+ Domain p a b}, Compatible (k := k) ρ →
      ∀ {L : ℕ}, 2 ≤ L → ∀ {f v : Domain p a b → ℝ},
        NP e L f → IntegralLift (k-e) L v → Single ρ k e L (L^C) f v := by
  obtain ⟨A,hA,hAe,H⟩ := monomials he hek (based_orbit hek
    (Trans.orbit e (k-1) k (by omega)))
  let u := (e+2)^2+1
  refine ⟨(u+1)*A*2,Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hA) (by decide),?_⟩
  intro p a b _ hp ρ hρ L hL f v hf hv
  obtain ⟨d,hd,G,hs,hc,r,hr,hr₀,hb,F,hF,hf'⟩ := hf.normalized
  obtain ⟨α,hα,_⟩ := Bin.expansion hF hs.ge
  let M := L^(u+1)
  have hl : L ≤ M := Nat.le_self_pow (by omega) _
  have hm : L*u ≤ M := by
    unfold M
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL _))
  have hsize : Fintype.card (Bin.Index G) ≤ M^A := by
    have h := size (hd.trans hl) (hL.trans hl) G
    rw [hs] at h
    exact h.trans (Nat.pow_le_pow_right (by omega) hAe)
  let R (i : Bin.Index G) (x : Domain p a b) := Bin.mon i.val (r x)
  have hcoeff (i : Bin.Index G) : Single ρ k e M (M^A) (R i) v :=
    H hp hρ (hL.trans hl) (hd.trans hl) G hs
      (hc.mono (pow_le_pow_right₀ (by norm_num) hl)) r hr hr₀
      (fun x => (hb x).trans (pow_le_pow_right₀ (by norm_num) hm)) v (hv.mono hl) i
  have hsum : f = fun x => ∑ i, α i * R i x :=
    funext fun x => (hf' x).trans (hα _)
  have hcomb := combine hsize (fun i => (hcoeff i).scale (α i))
  have hA' : (M^A)^2 = L^((u+1)*A*2) := by unfold M; rw [← pow_mul,← pow_mul,Nat.mul_assoc (u+1) A 2]
  rw [hA'] at hcomb
  unfold Single
  rw [hsum,weighted_sum R α]
  exact hcomb.pull id (fun c w h =>
    ⟨fun t => (h.1 t).trans (pow_le_pow_right₀ (by norm_num) hl),h.2⟩)

theorem aggregate (he : 1 ≤ e) (hek : e+1 < k) (a b : ℕ) : Carry k e a b := by
  obtain ⟨C,hC,H⟩ := single he hek
  refine ⟨C*2,Nat.mul_pos hC (by decide),fun L hL => ⟨k+1,?_⟩⟩
  intro p _ hp ρ hρ m hm F v hF hv
  let T := Fin m → Word k → ℤ
  let good := fun (c : Params k (Domain p a b)) (w : T) =>
    (∀ j t, |w j t| ≤ (2:ℤ)^L) ∧ (∀ j, Star e (w j) (v j) c)
  have hrow (j : Fin m) : Reduction ρ k e (L^C) good
      (fun c w => weighted (F j) c (w j)) :=
    (H hp hρ hL (hF j) (hv j)).pull (fun w : T => w j) (fun _ _ h => ⟨h.1 j,h.2 j⟩)
  have hcard : Fintype.card (Fin m) ≤ L^C := by
    rw [Fintype.card_fin]
    exact hm.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨Z,hZ,r,hr,B,hB,hc⟩ := combine hcard hrow
  rw [pow_mul L C 2]
  exact ⟨Z,hZ,r,hr,B,hB,fun x c hx w hw hs => hc x c hx w ⟨hw,hs⟩⟩

end Carry

theorem carry (k e a b : ℕ) (he : 1 ≤ e) (hek : e+1 < k) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    Carry k e a b :=
  Carry.aggregate he hek a b

#print Carry
#print axioms Carry.single
#print axioms Carry.aggregate
#print axioms carry
end Cyclic.Orders.Agreement
end
