import OrdersPoolShort

/-! Uniform clock pools with rank O(t^(b+1)) from independent
private boxes of rank O(t^b). The ambient group need not be
finite. The signed-sum guarantee and the common box refer to
the same set of possible clocks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G]
open Denom.Exact (IBox)
open Cube (pr)
open Filter

set_option maxHeartbeats 1200000 in
theorem common (b : ℕ) (hb : 1 ≤ b) (A : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G I : Type} [AddCommGroup G] [Fintype I] [Nonempty I]
      {d : ℕ}, (2^(t^b))^2 < p → (∀ g : G, p • g = 0) → d ≤ A*t^b →
      ∀ P : I → Fin d → G, ∃ S T : Finset G, ∃ m ≤ C*t^(b+1), ∃ U : Fin m → G,
      (T.card:ℝ) ≤ Real.exp (↑(C*t^(2*b+1):ℕ)) ∧
      (∀ x, Inside S (2^(A*t^b)) x → x ∈ T) ∧
      (∀ x ∈ S, IBox (8*t^b) U x) ∧
      99/100 ≤ pr (fun a : Fin (1+8*b) → I =>
        ∀ v, (∀ i, IBox (A*t^b) (P (a i)) v) → v ∈ S) := by
  obtain ⟨C,N,hC,H⟩ := torsion b hb (A+5) (by omega)
  obtain ⟨N',hN⟩ := eventually_atTop.1 (NearFour.Extract.eventually_small (2*C+1) (b+1))
  refine ⟨2*C,max N N',by omega,?_⟩
  intro t ht hNt p _ G I _ _ _ d hp hn hd P
  have ha := Nat.mul_le_mul_right (t^b) (show A ≤ A+5 by omega)
  obtain ⟨S,T,hcard,hs,H'⟩ := H t ht (le_of_max_le_left hNt) hn (hd.trans ha) P
  have h₀ : 0 ∈ S := by
    obtain ⟨a,h⟩ := Cube.pr_exists ((by norm_num : (0:ℝ) < 99/100).trans_le H')
    exact h 0 (fun _ => IBox.zero _ _)
  have hc : T.card ≤ ((2:ℕ)^(t^b))^(2*C*t^(b+1)) := by
    have h := hcard.trans (height _)
    rw [← pow_mul,show 2*(C*t^(2*b+1)) = t^b*(2*C*t^(b+1)) by
        rw [show 2*b+1 = b+(b+1) by omega,pow_add t b];ring,pow_mul] at h
    exact_mod_cast h
  have h₁ : t ≤ t^b := by simpa using Nat.pow_le_pow_right (show 0 < t by omega) hb
  have hd' : 2*C*t^(b+1)+1 ≤ (2^(t^b))^3 := by
    have hw := hN t (le_of_max_le_right hNt)
    rw [add_mul,one_mul] at hw
    have hh := Nat.one_le_pow (b+1) t (by omega)
    rw [← pow_mul]
    exact le_trans (by omega : _ ≤ 2^t) (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum (z : G) {m : ℕ} (hm : m ≤ 2^((A+5)*t^b)) (hz : Inside S m z) : z ∈ T := by
    obtain ⟨j,f,c,hf,hc',rfl⟩ := hz
    exact hs _ ⟨j,f,c,hf,hc'.trans hm,rfl⟩
  have he : (2^(t^b))^5 ≤ (2:ℕ)^((A+5)*t^b) := by
    rw [← pow_mul,add_mul]
    exact Nat.pow_le_pow_right (by decide) (by rw [mul_comm _ 5];omega)
  obtain ⟨m,hm,U,hU⟩ := short hp (ht.trans h₁) hn hd' S T h₀ (fun z => hsum z he) hc
  refine ⟨S,T,m,hm,U,hcard.trans (Real.exp_le_exp.mpr (by gcongr;omega)),
    fun z => hsum z (Nat.pow_le_pow_right (by decide) ha),hU,H'.trans (Cube.pr_mono ?_)⟩
  exact fun a h v hv => h _ (fun i => (hv i).mono ha)

#print axioms common
end Cyclic.Orders.Joint.Pool
end
