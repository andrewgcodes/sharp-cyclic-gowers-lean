import OrdersScaledFirstUniform

/-! Keep the row and prototype charts and the locations
of the original agreement fibres with the first word test.
The second comparison uses all three pieces of data. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open NearFour (StableGrid)
variable {E : Table π n m F} {D q L N B : ℕ}

section
variable [Fact (Nat.Prime p)]

structure Source (π : Vec r →+ G) (cover : Z →+ G) (F : ZMod p → ZMod p → G)
    (Q : Pair p → Prop) (n m s l C K t : ℕ) where
  E : Table π n m F
  j : ℕ
  k : ℕ
  R : Charts π cover E j k
  jle : j ≤ C*n
  kle : k ≤ C*n
  q : ℕ
  h : ℕ
  h' : ℕ
  a : ℕ
  c : ℕ
  P : Selection π F (fun x => rows Q (2*s) x ∧ (R.live x).q = q) q h h' l a c
    (K*n) (K*(1+0+j*t))
  hle : h ≤ C*n
  hle' : h' ≤ C*n
  ale : a ≤ C*n
  cle : c ≤ C*n

lemma Source.mult {Q : Pair p → Prop} {C K t : ℕ}
    (A : Source π cover F Q n m s l C K t) {x : ZMod p} (hx : A.P.T x) :
    (A.R.live x).q ∣ A.P.D := by
  rw [(A.P.uses x hx).2]
  exact A.P.mult

lemma Source.retained {Q : Pair p → Prop} {C K t : ℕ}
    (A : Source π cover F Q n m s l C K t) {Y : ZMod p → Prop}
    (hy : ∀ x, Y x → A.P.T x) (hh : eps b ≤ pr Y) :
    eps (b+2*s) ≤ pr (fun z => Y z.1 ∧ Q z) :=
  keep_rows (fun x hx => (A.P.uses x (hy x hx)).1) hh

#print axioms Source.mult
#print axioms Source.retained
end

/-! Every sample size is fixed before the word-length
constant. Use one common bound for the rank of the stable
clock, the denominator bits and the logarithm of the tag count. -/
section
def entry (u V R : ℕ) :=
  V + Tests.density u 1 (2+V) + u*(V+(V+(V+1))) + (1+budget u V) + R

lemma source_bounds {u V R : ℕ} (hn : 1 ≤ n) (hj : j ≤ V*n) (hs : s ≤ n) :
    V*n ≤ entry u V R*n ∧
    Tests.density u n (2*s+j) ≤ entry u V R*n ∧
    u*(j+(j+(j+n))) ≤ entry u V R*n ∧
    n+budget u j ≤ entry u V R*n ∧ R*n ≤ entry u V R*n := by
  have h₀ : 2*s+j ≤ (2+V)*n := by rw [add_mul];omega
  have h₁ : Tests.density u n (2*s+j) ≤ Tests.density u 1 (2+V)*n := by
    unfold Tests.density
    rw [add_mul _ (1*u),add_mul _ (1+_),add_mul 1,one_mul,one_mul,mul_comm u n,
      mul_right_comm (2+V) u]
    have h₂ := Nat.mul_le_mul_right u h₀
    omega
  have h₂ : u*(j+(j+(j+n))) ≤ u*(V+(V+(V+1)))*n := by
    rw [mul_assoc,add_mul,add_mul V (V+1),add_mul V 1,one_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₃ : n+budget u j ≤ (1+budget u V)*n := by
    unfold budget
    rw [add_mul 1,one_mul,add_mul V (u*(V+V)),mul_assoc u,add_mul V V]
    exact Nat.add_le_add_left (Nat.add_le_add hj (Nat.mul_le_mul_left u (Nat.add_le_add hj hj))) _
  unfold entry
  simp only [Nat.add_mul] at h₁ h₂ h₃ ⊢
  omega

#print axioms source_bounds
end

end Cyclic.Orders.Joint.ScaledPair
end
