import OrdersWordQueriesRequests

/-! Allow an arbitrary fixed number of samples of the
form one plus eight times a positive integer. The common list
enters with no enlargement by the extra rank parameter. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tests
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr pr_mono)
open Ordered (Idx)
open NearFour (Vec)
open NearFour.Three (Pass Family box_add box_sub box_neg)
open Drop (Trio total move)
open Replicas (three)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [AddCommGroup I] [Fintype I]
    {l n k d r e A m j s C b : ℕ} {W : Vec d} {U : Vec r}

section
def draws (b : ℕ) := 1+8*b

theorem uniform (b A : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t d r : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
      r ≤ A*n^3 → d ≤ A*n^4 →
      Family (draws b) (A*n) n r d (C*(1+d+r*t)) := by
  obtain ⟨C,N,hC,h⟩ := Wide.intersection b hb A ha
  refine ⟨C,N,hC,?_⟩
  intro n t d r hn ht ht' hn' hr hd X _ _ P W
  obtain ⟨j,U,hj,hU⟩ := h hn ht ht' hn' hr hd P W
  refine ⟨j,U,hj,(by norm_num : (9:ℝ)/10 ≤ 99/100).trans (hU.trans (pr_mono ?_))⟩
  intro a h v hv
  apply h v
  intro i
  obtain ⟨x,y,hx,hy,he⟩ := hv i
  exact ⟨x,y,hx,hy,he.symm⟩

def price (A C : ℕ) := 1+3*A+C*(1+A+A)

lemma scales {t u : ℕ} (hn : 2 ≤ n) (ht' : t ≤ n)
    (hd : d ≤ A*n^3) (hr : r ≤ A*n^3) (hu : u ≤ C*(1+d+r*t)) :
    r+r+r ≤ price A C*n^3 ∧ d+u ≤ price A C*n^4 := by
  have h₀ : n^3 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ := hd.trans (Nat.mul_le_mul_left A h₀)
  have h₂ : r*t ≤ A*n^4 := (Nat.mul_le_mul hr ht').trans_eq (by ring)
  have h₃ : 1+d+r*t ≤ (1+A+A)*n^4 := by
    rw [add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) h₁) h₂
  constructor
  · rw [show r+r+r=3*r by omega]
    apply (Nat.mul_le_mul_left 3 hr).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold price;omega)
  apply (Nat.add_le_add h₁ (hu.trans (Nat.mul_le_mul_left C h₃))).trans
  rw [← mul_assoc C,← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold price;omega)

#print axioms uniform
#print axioms scales
end

/-! Both tests are available with rank linear in the
common rank plus the private rank times t. Their domains and the
sizes of their query sets have no dependence on the precision. -/
section
def charge (C C' : ℕ) := C'*(C+4)

lemma bound {t u C' : ℕ} (h : u ≤ C*(1+d+r*t)) :
    C'*(1+(d+u)+(r+r+r)*t) ≤ charge C C'*(1+d+r*t) := by
  unfold charge
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  conv_rhs => rw [add_mul]
  conv_lhs => rw [add_mul,add_mul]
  omega

theorem prepare (b A : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ A) :
    ∃ L H N : ℕ, 1 ≤ L ∧ A ≤ H ∧ ∀ {n t d r : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
      d ≤ A*n^3 → r ≤ A*n^3 →
      ∀ {I : Type} [AddCommGroup I] [Fintype I] {s : ℕ}
        (key : I → I → Idx n) (S : I → Prop), eps s ≤ pr S →
        ∀ (P : I → Vec r) (W : Vec d),
          ∃ D : First (draws b) (A*n) n s W P key S,
            Nonempty (Second D (H*n) (L*(1+d+r*t))) := by
  obtain ⟨C,N,hC,h⟩ := uniform b A hb ha
  obtain ⟨C',N',hC',h'⟩ := uniform b (price A C) hb (by unfold price;omega)
  refine ⟨charge C C',price A C,max N N',Nat.mul_pos hC' (by omega),by unfold price;omega,?_⟩
  intro n t d r hN ht ht' hn hd hr I _ _ s key S hS P W
  have h₀ : 2 ≤ n := ht.trans ht'
  have hd' := hd.trans (Nat.mul_le_mul_left A (show n^3 ≤ n^4 from
    Nat.pow_le_pow_right (by omega) (by decide)))
  have hj : 1 ≤ draws b := Nat.le_add_right _ _
  obtain ⟨D,hD⟩ := first key S hS P W hj (h (le_of_max_le_left hN) ht ht' hn hr hd')
  obtain ⟨hr',hU⟩ := scales h₀ ht' hd hr hD
  obtain ⟨T⟩ := second D hj (h' (le_of_max_le_right hN) ht ht' hn hr' hU)
  refine ⟨D,⟨⟨T.c,T.z,T.w,T.E,T.u,T.U,fun x => (T.size x).trans (bound hD),
    T.pop,T.ref,T.other_ref,T.base,T.copies,T.same,T.test⟩⟩⟩

#print axioms prepare
end

end Cyclic.Orders.Joint.Tests
end
