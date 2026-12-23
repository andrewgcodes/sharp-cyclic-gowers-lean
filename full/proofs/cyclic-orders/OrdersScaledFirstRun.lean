import OrdersScaledCompareProduct

/-! Both the partner tag and the fixed tags can be
matched with one bounded alphabet. The size of this alphabet
does not depend on the word length. -/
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
def fixed (R : Charts π cover E j k) (a : Fin b → ZMod p) (c : Fin b → Idx n) :=
  Fin.append (fun i => (R.live (a i)).Y) (fun i => (R.proto (c i)).Y)

theorem Charts.fixed_lift (R : Charts π cover E j k) (a : Fin b → ZMod p)
    (c : Fin b → Idx n) (i : Fin (b+b)) : Lifts j (fixed R a c i) := by
  cases i using Fin.addCases with
  | left i => simpa [fixed] using (R.live (a i)).lift
  | right i => simpa only [fixed,Fin.append_right] using (R.proto (c i)).lift

def tag (R : Charts π cover E j k) (a : Fin b → ZMod p) (c : Fin b → Idx n)
    (x z : ZMod p) (i : Fin b) :=
  ((R.live (a i)).u z,(R.proto (c i)).u z,
    (R.live (a i-x)).u z,E.tag x (a i-x) z)

lemma tag_card :
    Fintype.card (Fin b → Idx j × Idx j × Idx j × Idx n) = 2^(b*(j+(j+(j+n)))) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fin,← pow_add,← pow_mul]
  rw [mul_comm]
end

/-! All partners control the same live word. Only after
this simultaneous test do we use the multiplier of the common
progression. -/
section
variable [Fact (Nat.Prime p)]
variable {S : ZMod p → Prop} {a : ℕ} (R : Charts π cover E j k)

def columns (R : Charts π cover E j k) (x : ZMod p) := (R.live x).box

theorem run_test
    (Q : Initial π b L N a s (fun _ : Fin 0 => 0) (columns R) E.key S)
    (hs : ∀ x, S x → (R.live x).q = q)
    (hk : m+n ≤ k) (hj : j ≤ k) (hL : budget b j+l+k+4 ≤ L)
    (hq : q ∣ D) (hD : D ≤ 2^(budget b j))
    (hF : ∀ i, (R.live (Q.a i)).q ∣ D ∧ (R.proto (Q.c i)).q ∣ D)
    {x : ZMod p} (hx : Q.T x) {w : Formal (ZMod p)} (hw : w.length ≤ 2^l)
    (ht : w.Valid (tag R Q.a Q.c x)) (hh : w.eval id = 0)
    (hY : ∀ i, w.eval (fixed R Q.a Q.c i) = 0) :
    NearBox π (2^N) Q.U N ((Q.D*D) • w.eval (F x)) := by
  rw [mul_smul]
  apply Q.test x hx
  intro i
  let y := Q.a i - x
  have hy : S y := Q.live x hx i
  have he : x+y = Q.a i := by unfold y;abel
  have hc : E.key x y = Q.c i := congrFun (Q.same x hx) i
  have h₀ : (R.live y).q ∣ D := (hs y hy).symm ▸ hq
  have h₁ : (R.live (x+y)).q ∣ D := by rw [he];exact (hF i).1
  have h₂ : (R.proto (E.key x y)).q ∣ D := by rw [hc];exact (hF i).2
  have hp : w.Valid (R.live y).u :=
    ht.mono fun _ _ e => congrArg (fun z => z.2.2.1) (congrFun e i)
  have ht' : w.Valid (E.tag x y) :=
    ht.mono fun _ _ e => congrArg (fun z => z.2.2.2) (congrFun e i)
  have h₃ : w.Valid (R.live (x+y)).u := by
    rw [he]
    exact ht.mono fun _ _ e => congrArg Prod.fst (congrFun e i)
  have h₄ : w.Valid (R.proto (E.key x y)).u := by
    rw [hc]
    exact ht.mono fun _ _ e => congrArg (fun z => z.2.1) (congrFun e i)
  have h₅ : w.eval (R.live (x+y)).Y = 0 := by
    rw [he]
    simpa [fixed] using hY (i.castAdd b)
  have h₆ : w.eval (R.proto (E.key x y)).Y = 0 := by
    rw [hc]
    simpa only [fixed,Fin.append_right] using hY (i.natAdd b)
  have hu := R.compare x y hk hj hw hh hp ht' h₃ h₄ h₅ h₆ hD h₀ h₁ h₂
  obtain ⟨z,hz,hu⟩ := hu.mono (pow_le_pow_right₀ (by norm_num) hL) hL
  exact ⟨z,0,hz,IBox.zero _ _,by rwa [add_zero]⟩

#print axioms run_test
end

end Cyclic.Orders.Joint.ScaledPair
end
