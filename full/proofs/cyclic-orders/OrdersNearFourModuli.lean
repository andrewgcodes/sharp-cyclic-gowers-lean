import OrdersLowerNearFourAllModuli
import OrdersApexFibre

/-! Sparse agreement on all cyclic powers at the original real
density parameter. The prime used in the proof is auxiliary. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Nil
open scoped Classical
set_option autoImplicit false

theorem sparse_moduli (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (K : ℝ), 2 ≤ K → ∀ {N : ℕ} [NeZero N],
    ∀ (A : (Fin b → ZMod N) → Prop) (q : (Fin b → ZMod N) → ℝ),
      1/K ≤ Cube.pr (exactCube (d := k) A q) →
      ∃ B : (Fin b → ZMod N) → Prop, (∀ x, B x → A x) ∧ 1/K^C ≤ Cube.pr B ∧
      ∃ (d L : ℕ), d ≤ L ∧ (L:ℝ) ≤ C * Real.logb 2 (2*K)^C ∧
        ∃ G : Nil.Model d, G.step = k-1 ∧ G.PresentationHeight (2^L) ∧
          G.ChartBound ((2:ℝ)^L) ∧ ∃ g : (Fin b → ZMod N) → Nil.Vec d, G.Polynomial g ∧
            (∀ x, ‖g x‖ ≤ (2:ℝ)^L) ∧ ∃ F : Nil.Vec d → ℝ, Bin.Form G (k-1) F ∧
              ∀ x, B x → q x = F (g x) := by
  obtain ⟨a,ha,h⟩ := sparse_all_moduli k b hk hb
  let c := 1+(1+k)*k
  let m := a+c
  have hc : 1 ≤ c := Nat.le_add_right 1 _
  have ham : a ≤ m := Nat.le_add_right _ _
  refine ⟨exponent m,by unfold exponent;omega,?_⟩
  intro K hK N _ A q hq
  have hp : 0 < K := by linarith
  obtain ⟨ht,n,hn,hn',hs,hl⟩ := Control.Period.choose_scale
    (show 0 < 1/K by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  rw [one_div,div_inv_eq_mul] at ht hn'
  obtain ⟨B,f,hB,hpr,⟨d,hd,G,hk',hG,g,hg,hb',F,hF,hf⟩,he⟩ :=
    h n hn A q (hs.trans ((div_le_self (by positivity : 0 ≤ 1/K) (by norm_num)).trans hq))
  let L := n^a*c
  have hL : n^a ≤ L := Nat.le_mul_of_pos_right _ hc
  have hLm : L ≤ m*n^m := by
    rw [show L = n^a*c from rfl,mul_comm]
    exact Nat.mul_le_mul (Nat.le_add_left c a) (Nat.pow_le_pow_right (by omega) ham)
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL
  refine ⟨B,hB,(scale_density hK hl m).trans
    ((eps_le (Nat.mul_le_mul_right n ham)).trans hpr),d,L,hd.trans hL,
    (Nat.cast_le.mpr hLm).trans (scale_dim ht hn' m),G,hk',?_,hG.mono hpow,g,hg,
    fun x => (hb' x).trans hpow,F,hF,fun x hx => (he x hx).trans (hf x)⟩
  have hheight : basicHeight G.step ((2:ℝ)^(n^a)) ≤ 2^L := by
    rw [basicHeight,hk',Nat.sub_add_cancel hk,Nat.ceil_le]
    push_cast
    unfold L c
    rw [pow_mul (2:ℝ) (n^a) (1+(1+k)*k),pow_add,pow_one,pow_mul, pow_add, pow_one]
  exact fun i j l => (hG.presentation i j l).trans (Nat.cast_le.mpr hheight)

#print axioms sparse_moduli
end Cyclic.Orders.NearFour
end
