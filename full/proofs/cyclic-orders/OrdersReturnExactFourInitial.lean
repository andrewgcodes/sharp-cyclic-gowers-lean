import OrdersReturnExactFourLeading

/-! The initial measured graph follows from the refined representation.
Passive integer digits enter only in the error term. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Start
variable {p n L d m e r s A t : ℕ} {B : ℝ}


lemma track_bound {d k : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (hk : k ≤ n*n)
    (hb : 0 ≤ B) :
    ((d:ℝ)+k)*((B+B)*2^n) ≤ 2^(5*n)*B := by
  have h : d+k ≤ 2^(n+n+1) := by
    have hm : n*n ≤ 2^(n+n) := by
      rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    rw [pow_succ,mul_two]
    exact Nat.add_le_add ((hd.trans (Nat.le_mul_of_pos_right _ hn)).trans hm) (hk.trans hm)
  have h' : (d:ℝ)+k ≤ 2^(n+n+1) := by exact_mod_cast h
  have hh : (2:ℝ)^(n+n+1) * (2*2^n) ≤ 2^(5*n) := by
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (B+B)*2^n)).trans ?_
  convert mul_le_mul_of_nonneg_right hh hb using 1
  ring

variable [NeZero p] {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {U : Vec d}

lemma tracks (hn : 1 ≤ n) (hd : d ≤ n) (he : e ≤ n*n) {ξ : Index p → ZMod p}
    {W : Vec e} {D : Index p → Prop} {P : BiAffine r s} {Q : Fin d → BiAffine r s}
    (h : Refined n D (fun a b => ((ξ (a,b)).val:ℝ)/p) X Y U W P Q)
    {k : ℕ} (S : Stack k X Y U) (hkn : 5*n ≤ k) (a : Index p) (ha : D a) :
    Tracks S.γ (fun i => character p (W i)) (2^k) (test S P Q a) (ξ a) := by
  obtain ⟨v,z,hv,hq,hz,hξ⟩ := h _ _ ha
  intro y l b hl hb
  have hl' (i) : |l i| ≤ max ‖l‖ ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (le_max_left _ _)
  have hb' (i) : |b i| ≤ max ‖l‖ ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (le_max_right _ _)
  have hm : 0 ≤ max ‖l‖ ‖b‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hc := hl S.clock
  rw [S.clock_eq,one_mul] at hc
  obtain ⟨j,hj⟩ := initial_value (ξ a) y (l S.clock) U W v z
    (fun i => (Q i).eval (X a.1) (Y a.2)) (P.eval (X a.1) (Y a.2)) (l ∘ S.extra) b
    hc (fun i => by rw [← S.extra_eq i]; exact hl _) hb (hl' _) (fun _ => hl' _) hb'
    hv hz hq hξ
  rw [test_apply]
  exact ⟨j,hj.trans ((track_bound hn hd he hm).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkn) hm))⟩

end Start

open Start

theorem initial : Initial := by
  intro A hA
  obtain ⟨C,hC,h⟩ := stack A
  refine ⟨C+5*A,by omega,?_⟩
  intro t ht
  have ht' : 2 ≤ t^8 := ht.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨R,hR⟩ := h _ ht'
  refine ⟨R,?_⟩
  intro p _ hp D ξ r s d e X Y U W P Q hX hY hd he hq
  obtain ⟨S⟩ := hR hp X Y U hX hY hd
  have hk : C*t^8 ≤ (C+5*A)*t^8 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hn : 1 ≤ A*t^8 := Nat.mul_pos hA (by omega)
  have h5 : 5*(A*t^8) ≤ (C+5*A)*t^8 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have he' : e ≤ A*t^8*(A*t^8) := by
    apply he.trans
    rw [show 10 = 8+2 from rfl,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 8)).trans
      (Nat.le_mul_of_pos_left _ hA))
  let S' : Stack ((C+5*A)*t^8) X Y U :=
    { S with lifts := PairProof.lift_up S.lifts hk, stable := PairProof.stable_up S.stable hk }
  obtain ⟨T,hT⟩ := test_leading S' P Q
  exact ⟨_,S'.γ,fun i => character p (W i),S'.Z,T,test S' P Q,S'.lifts,S'.stable,S'.char,
    ⟨S'.clock,S'.clock_eq⟩,hT,tracks hn hd he' hq S' h5⟩

#print axioms initial
end Cyclic.Orders.NearFour.Exact.Test
end
