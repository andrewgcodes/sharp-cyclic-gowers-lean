import OrdersRebasePull

/-! Retain a single guarded description on a composite
modulus, including the translated cutoff and both clock
entries. The affine slopes do not enter the width bounds. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm GuardedPair Based value)
open Gowers
open NearFour (blockIndex)
variable {N p n C P : ℕ} [NeZero N] {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {w : ZMod p → ℂ}


open Sharp (eps)

def NormalForm (C n : ℕ) {N : ℕ} (f : ZMod N → ℂ) : Prop :=
  ∃ r ≤ C*n+2, ∃ s ≤ C*n^2+2, ∃ (U : ZMod N → Vec r) (V : ZMod N → Vec s)
    (W : ZMod N → ℂ) (F : CubicForm r) (H : QuadraticForm s),
    Based (64*(2:ℝ)^(C*n)) U V W ∧ Shear.HasClock V ∧ f = value F H U V W

theorem pulled_normal {f : ZMod N → ℂ} (h : Seed.Pulled C n P f) :
    NormalForm C n f := by
  obtain ⟨p,_,_,_,t,q,g,ha,_,rfl⟩ := Shear.pull_affine h
  obtain ⟨r,hr,s,hs,X,Y,w,F,H,hg,he⟩ := ha
  have he' : g = value F H X Y w := funext he
  rw [he']
  obtain ⟨U,V,W,F',H',hb,hc,heq⟩ := based_pull hg t q.val F H
  rw [show (32:ℝ)*(2*2^(C*n)) = 64*2^(C*n) by ring] at hb
  exact ⟨r+2,Nat.add_le_add_right hr _,s+2,Nat.add_le_add_right hs _,U,V,W,F',H',hb,hc,heq⟩

theorem normal_large (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) [NeZero N], 16 ≤ N →
    ∀ f : ZMod N → ℂ, Bdd f → eps (A*n) ≤ U 4 f →
      ∃ g, NormalForm C n g ∧ Bdd g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨C,hC,H⟩ := Seed.large_charts A
  refine ⟨C,hC,?_⟩
  intro n hn N _ hN f hf hu
  obtain ⟨g,hg,hb,hcorr⟩ := H n hn 0 N hN f hf hu
  exact ⟨g,pulled_normal hg,hb,hcorr⟩

#print axioms pulled_normal
#print axioms normal_large

end Cyclic.Orders.Joint.Rebase
end
