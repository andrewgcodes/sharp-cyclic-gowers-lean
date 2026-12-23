import OrdersPoolRate

/-! A single finite set contains the whole signed sumset. This
uses a long convolution power of the same noise law and does
not count supports of minimal presentations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]
open Denom.Exact (IBox)
open Cube (pr)
open Filter

set_option maxHeartbeats 800000 in
theorem finite (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]
      {d : ℕ}, d ≤ A*t^b → ∀ P : I → Fin d → G,
    ∃ S T : Finset G, (T.card:ℝ) ≤ Real.exp (↑(C*t^(2*b+1):ℕ)) ∧
      (∀ x, Inside S (2^(A*t^b)) x → x ∈ T) ∧
      99/100 ≤ pr (fun a : Fin (1+8*b) → I =>
        ∀ v, (∀ i, IBox (A*t^b) (P (a i)) v) → v ∈ S) := by
  obtain ⟨C,hC,H⟩ := NearFour.capacity b hb A ha
  let K := price A C b
  obtain ⟨N,hN⟩ := eventually_atTop.1 (NearFour.Extract.eventually_small (324*K+1) (2*b+1))
  refine ⟨8*K,N,Nat.mul_pos (by decide) (price_pos hC A b),?_⟩
  intro t ht hNt G I _ _ _ _ d hd P
  let s := stretch A*t
  have hs : t ≤ s := Nat.le_mul_of_pos_left _ (by unfold stretch;omega)
  have hpow := Nat.pow_le_pow_left hs b
  have hn : 1 ≤ s^b := Nat.one_le_pow _ _ (by omega)
  obtain ⟨Z,S,hZ,hS,hgood⟩ := H s (ht.trans hs) (hd.trans (Nat.mul_le_mul_left A hpow))
    (Nat.zero_le _) P (Fin.elim0 : Fin 0 → G)
  let J := C*s^b*(1+0+d*s)
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.mul_pos hC hn) (by omega))
  have hw : J ≤ K*t^(2*b+1) := width_bound A C ht hd
  have ht' := budget hb ht (hN t hNt) hw A
  have hlen : 1 ≤ (2:ℕ)^(A*t^b) := Nat.one_le_two_pow
  have hd' : 324*(J:ℝ)*(↑((2:ℕ)^(A*t^b)):ℝ)^2 < ((2:ℕ)^(s^b-1):ℕ) := by exact_mod_cast ht'
  obtain ⟨T,hT,hsum⟩ := capture S Z (m:=2^(s^b-1)) hJ hlen hd'
    (fun j hj h => hZ j hj (h.trans (half hn))) (fun v hv => by
      simpa only [variation,one_smul] using hS v hv 1 Nat.one_le_two_pow)
  refine ⟨S,T,hT.trans (Real.exp_le_exp.mpr ?_),hsum,hgood.trans (Cube.pr_mono ?_)⟩
  · rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left 8 hw
  intro a h v hv
  exact h v (fun i => ⟨v,0,(hv i).mono (Nat.mul_le_mul_left A hpow),IBox.zero _ _,add_zero _⟩)

#print axioms finite
end Cyclic.Orders.Joint.Pool
end
