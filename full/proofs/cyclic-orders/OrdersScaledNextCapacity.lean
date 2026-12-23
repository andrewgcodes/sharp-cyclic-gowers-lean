import OrdersScaledFixRun

/-! The second test has six private lists of rank j
and one first-test list of rank at most a constant times
1 + jt. Its sample count depends only on the rank exponent. -/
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
open Drop (Trio)
open NearFour.Exact
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D q L N B : ℕ}
variable {w : Formal (ZMod p)} {R : Charts π cover E j k}
open Drop (move)
open NearFour.Three (Enforce labels together)
variable {S : ZMod p → Prop} {M c' : ℕ} {t t' : Trio (ZMod p)}
    {o : ZMod p × ZMod p} {u v z : Formal (ZMod p)}
variable {e : ℕ} {P : Selection π F S q s c' L a c N B}


lemma Family.smaller {V O H J V' : ℕ}
    (hf : Family π b V O H d e J) (hle : V' ≤ V) :
    Family π b V' O H d e J := by
  intro I _ _ P W
  obtain ⟨i,U,D,hi,hD,hD',hh⟩ := hf P W
  refine ⟨i,U,D,hi,hD,hD',hh.trans (Cube.pr_mono ?_)⟩
  intro z hz x hx
  apply hz
  intro j
  obtain ⟨y,w,hy,hw,he⟩ := hx j
  exact ⟨_,_,hy.mono hle,hw.mono hle,he.mono (pow_le_pow_right₀ (by norm_num) hle)⟩

theorem second_capacity (b A : ℕ) (hb : 1 ≤ b) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G : Type} [AddCommGroup G] {r j e V : ℕ}, r ≤ 2^(A*n) → j ≤ A*n →
      e ≤ A*(1+j*t) → V ≤ A*n →
    ∀ π : Vec r →+ G,
      Family π (1+8*b) V (C*n) n (j+j+j+(j+j+j)) e (C*(1+e+(j+j+j+(j+j+j))*t)) := by
  let W := A*(1+A)+6*A
  obtain ⟨C,N,hC,h⟩ := family b W hb
  refine ⟨C,N,hC,?_⟩
  intro n t hn ht ht' hnt G _ r j e V hr hj he hV π
  have hp : 1 ≤ n := by omega
  have hm : A ≤ W := by unfold W;omega
  have h₀ : r ≤ 2^(W*n) := hr.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ hm))
  have h₁ : j+j+j+(j+j+j) ≤ W*n^3 := by
    calc _ = 6*j := by ring
         _ ≤ 6*(A*n) := Nat.mul_le_mul_left _ hj
         _ = 6*A*n := by ring
         _ ≤ _ := Nat.mul_le_mul (by unfold W;omega) (Nat.le_self_pow (by decide) _)
  have h₂ : e ≤ W*n^4 := by
    calc _ ≤ A*(1+j*t) := he
         _ ≤ A*(n^2+(A*n)*n) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (one_le_pow₀ hp) (Nat.mul_le_mul hj ht'))
         _ = A*(1+A)*n^2 := by ring
         _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right hp (by decide))
  intro X _ _ P W'
  exact Family.smaller (π:=π) (b:=1+8*b) (V:=W*n) (O:=C*n) (H:=n)
    (J:=C*(1+e+(j+j+j+(j+j+j))*t)) (h hn ht ht' hnt h₀ h₁ h₂ π)
    (hV.trans (Nat.mul_le_mul_right _ hm)) P W'

#print axioms second_capacity

end Cyclic.Orders.Joint.ScaledPair
end
