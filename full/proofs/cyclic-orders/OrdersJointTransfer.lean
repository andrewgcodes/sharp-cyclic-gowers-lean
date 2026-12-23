import OrdersJointProduct
import OrdersGowersNormalize

/-! On the lifted orbit both the cutoff and the variation of the
signal multiplied by the cutoff have controlled cost. Extend the
entire product only once. Its dimension is never raised to a power. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Normalization Nil.Transfer
open NearFour (blockIndex Vec)
open Sharp (eps)
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
variable {N p D n k : ℕ} [NeZero N] [NeZero p]

def Orbit (k D n : ℕ) (g : ZMod N → ℂ) : Prop :=
  ∃ d ≤ D, ∃ G : Nil.Model d, G.step = k ∧ G.Realized ∧
    ∃ a, G.Linear N a ∧ (∀ i : ℕ, 0 < i → i < N → ¬Nil.integral (G.pow a i)) ∧
      ∃ F, G.Decoder 1 ((2:ℝ)^n) F ∧ ∀ x, F (G.orbit a x) = g x

lemma Block.orbit {g : ZMod p → ℂ} (h : Block k D n g) (hb : Bdd g)
    (t : ZMod N) (q : Fin (copies N p)) :
    Orbit k D (n+2) (pullTest t q.val g) := by
  obtain ⟨d,hd,G,hs,hG,a,ha,hi,hL⟩ := h t q
  refine ⟨d,hd,G,hs,hG,a,ha,hi,?_⟩
  have hstep (x y : ZMod N) :
      ‖pullTest t q.val g x - pullTest t q.val g y‖ ≤
        ((2:ℝ)^n + 2^n)*G.dist (G.orbit a x) (G.orbit a y) := by
    let u := g (blockIndex p t q.val x)
    let v := g (blockIndex p t q.val y)
    have e : pullTest t q.val g x - pullTest t q.val g y =
        (cutoff (x-t):ℂ)*(u-v) + (((cutoff (x-t)-cutoff (y-t):ℝ):ℂ))*v := by
      change _ * u - _ * v = _
      rw [Complex.ofReal_sub]
      ring
    rw [e,add_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (hL x y).2 ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hL x y).1)
  obtain ⟨F,hF,he⟩ := G.extend_decoder (G.orbit a) (pullTest t q.val g) (by positivity)
    (fun x => pullTest_bound hb t x q.val) hstep
  refine ⟨F,weaken hF ?_,he⟩
  have ht : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff];norm_num
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by rw [pow_add];ring)

lemma small_orbit (hk : 1 ≤ k) (hN : N < 16) (hD : 1 ≤ D) (hn : 7 ≤ n) (a : ZMod N) :
    Orbit k D n (chi a) := by
  let G := circle (k+1) (by omega)
  let u : Vec 1 := fun _ => 1/(N:ℝ)
  have hpos : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨hr,hp⟩ := circle_heights (s := k+1) (by omega)
  refine ⟨1,hD,G,rfl,G.realized hr hp,u,?_,?_,_,
    weaken (circle_decoder (k := k) (by omega) (a := a.val) (a.val_lt.trans hN).le)
      (pow_le_pow_right₀ (by norm_num) hn),?_⟩
  · intro i
    exact ⟨1,by unfold G u; rw [circle_pow,div_self hpos.ne',Int.cast_one]⟩
  · intro i hi hil hi'
    obtain ⟨z,hz⟩ := hi' 0
    unfold G u at hz
    rw [circle_pow] at hz
    have hz₀ : (0:ℝ) < z := hz ▸ div_pos (Nat.cast_pos.mpr hi) hpos
    have hz₁ : (z:ℝ) < 1 := hz ▸ (div_lt_one hpos).mpr (Nat.cast_lt.mpr hil)
    have h₀ : (0:ℤ) < z := by exact_mod_cast hz₀
    have h₁ : z < 1 := by exact_mod_cast hz₁
    omega
  intro x
  unfold G u
  rw [Nil.Model.orbit,circle_pow,chi_val,mul_div_assoc]

lemma Orbit.normalize {f g : ZMod N → ℂ} {m : ℕ}
    (h : Orbit k D n g) (hc : eps m ≤ corr f g) :
    Output k D f (eps (n+1+m)) := by
  obtain ⟨d,hd,G,hs,hG,a,ha,hi,F,hF,he⟩ := h
  rw [show eps (n+1+m) = eps (n+1)*eps m from by
    rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]]
  refine realize hd hs hG ha hi hF (by positivity) he hc (eps_pos _).le ?_
  rw [eps,one_div,inv_mul_le_iff₀ (by positivity),pow_succ,mul_one,mul_two]
  exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl

#print axioms Block.orbit
#print axioms small_orbit
#print axioms Orbit.normalize
end Cyclic.Orders.Joint
end
