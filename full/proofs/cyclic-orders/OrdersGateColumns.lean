import OrdersGateIntegral

/-! The genuine column lifts are taken in one pass,
preserving the integral evaluations on every shorter test. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → G} {u : (I → ℤ) → Z d}

def Realized (A : I → Z m) (F : I → G) (B : Fin d → G)
    (v : I → Vec d) (L : Fin d → Z m →+ ℝ) (n b : ℕ) : Prop :=
  (∀ i, ‖v i‖ ≤ (2:ℝ)^b) ∧ (∀ i j, quotient (v i j) = quotient (L j (A i))) ∧
    ∀ w, Tests A n w → ∃ t : Z d, read B t = eval F w ∧ realZ t = eval v w

theorem columns (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    (g : I → Vec d) (hg₀ : g o = 0) (hg : ∀ i, ‖g i‖ ≤ Frame.cap a)
    (he : ∀ w, Tests A q w → ∃ t : Z d, read B t = eval F w ∧ realZ t = eval g w) :
    ∃ (v : I → Vec d) (L : Fin d → Z m →+ ℝ), v o = 0 ∧ Realized A F B v L n (3*a+6) := by
  have hu (j : Fin d) (w) (hw : Tests A q w) :
      quotient (eval (fun i => g i j) w) = 0 := by
    obtain ⟨t,_,he'⟩ := he w hw
    rw [← eval_vector,← he']
    exact quot_int _
  choose L v hv₀ hv₁ hv₂ hv₃ using fun j => Test.correct h ho hk hq hs
    (fun i => g i j) (by rw [hg₀];rfl) (hu j)
  refine ⟨fun i j => v j i,L,funext hv₀,fun i => ?_,fun i j => hv₂ j i,fun w hw => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    have ht := (norm_le_pi_norm (g i) j).trans (hg i)
    rw [Real.norm_eq_abs,Frame.cap,Frame.limit,pow_add _ (3*a),pow_add _ (2*a),
      mul_comm 3 a,mul_comm 2 a,pow_mul,pow_mul] at ht
    have hs₀ : eps s ≤ 1 := by simpa [eps] using eps_le (Nat.zero_le s)
    have ha : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
    rw [pow_add _ (3*a),mul_comm 3 a,pow_mul]
    have hh := abs_sub_abs_le_abs_sub (v j i) (g i j)
    linarith only [ht,hv₁ j i,hs₀,hh,one_le_pow₀ ha (n:=3)]
  have hn : n ≤ q := by unfold horizon at hq;omega
  obtain ⟨t,ht,he'⟩ := he w ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) hn),hw.2⟩
  refine ⟨t,ht,?_⟩
  rw [he']
  funext j
  rw [eval_vector,eval_vector]
  exact (hv₃ j w hw).symm

#print axioms columns
end Cyclic.Orders.Joint.Gate
end
