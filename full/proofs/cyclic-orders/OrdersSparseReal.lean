import OrdersPrecision
import OrdersNetworkReverse
import OrdersCoefficients
import OrdersLowerOne
import OrdersLowerAgreement

/-! The forward construction can enlarge the prime-power group
a bounded number of times. The reverse construction runs on that
one final domain. Only after finding a common readout do we select
a section back to the original group. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem sparse_step_of_face (step : FaceStep) {k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ih : SparseReal (k-1) a b) : SparseReal k a b := by
  obtain ⟨A,hA,start⟩ := initial hk ih
  obtain ⟨c,h,B,hB,fwd⟩ := forward_induct step k (k-2) a b (by omega) ha hb
  obtain ⟨R,hR,rev⟩ := reverse_section h (reverse k (k-2) c b hk (by omega)
    (ha.trans h) hb (fun e _ => lower_induct step e c b)
    (fun t _ _ => Coefficients.integral_height t))
  obtain ⟨r,hr,loss⟩ := precision k A B
  let C := r*A*B*R + R*(A+1)
  refine ⟨C,Nat.succ_le_of_lt (by unfold C; positivity),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := loss hn
  let L := n^r
  let M := L^A
  let U := M^B
  have hnL : n ≤ L := Nat.le_self_pow (by omega) _
  have hLM : L ≤ M := Nat.le_self_pow (by omega) _
  have hMU : M ≤ U := Nat.le_self_pow (by omega) _
  have hsmall : B*eps L ≤ 1 := by
    have hh : eps (A*n) ≤ 1 := by simpa [Sharp.eps] using eps_le (Nat.zero_le (A*n))
    exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg B) (eps_pos L).le)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))).trans
      (h₂.trans (by linarith))
  obtain ⟨P,hP⟩ := start n L hn hnL
  obtain ⟨Q,hQ⟩ := fwd M ((hn.trans hnL).trans hLM)
  obtain ⟨S,hS⟩ := rev U (((hn.trans hnL).trans hLM).trans hMU)
  refine ⟨max P (max Q S),?_⟩
  intro p _ hp V q hq
  obtain ⟨hpP,hrest⟩ := max_le_iff.mp hp
  obtain ⟨hpQ,hpS⟩ := max_le_iff.mp hrest
  obtain ⟨W,g,hW,hw,hg,hx⟩ := hP hpP V q hq
  obtain ⟨Z,hZ,T,hT,he⟩ := hQ hpQ (eps_le hLM) hsmall g hx
  obtain ⟨D,hD,hpr,hd⟩ := retain hw hg hZ hT he h₂
  have hpr' : 2 ≤ A*n+1 := by have := Nat.le_mul_of_pos_left n hA;omega
  obtain ⟨E,f,hE,hε,hf,hf'⟩ := hS hpS hpr' ((h₁.trans hLM).trans hMU) V q D
    (fun x hd => hW _ (hD x hd)) hpr hd
  refine ⟨E,f,hE,(eps_le ?_).trans hε,hf.mono ?_,hf'⟩
  · apply le_trans _ (Nat.mul_le_mul_right n (Nat.le_add_left (R*(A+1)) (r*A*B*R)))
    rw [mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
  · have hC : r*A*B*R ≤ C := Nat.le_add_right _ _
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) hC)
    rw [pow_mul,pow_mul,pow_mul]

theorem sparse_of_face (step : FaceStep) (k a b : ℕ) (hk : 1 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : SparseReal k a b := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact sparse_real_one a b
    exact sparse_step_of_face step (by omega) ha hb (ih (by omega))

#print axioms sparse_step_of_face
#print axioms sparse_of_face
end Cyclic.Orders.Agreement
end
