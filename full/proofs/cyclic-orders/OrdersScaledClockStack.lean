import OrdersScaledRowsFreeze
import OrdersGowersNearFourPredict

/-! Stack the existing private lists without changing
any of their character lifts or introducing a new tag. A
zero word in the stack vanishes in every constituent. -/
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
open NearFour (StableGrid stable_grid with_clock)
open NearFour.PairProof (pack_regular)


lemma stack (Y : Fin m → ZMod p → Vec j) (h : ∀ i, Lifts j (Y i))
    (hj : j ≤ n) (hm : m*j ≤ n) :
    ∃ V : ZMod p → Vec (m*j), Lifts n V ∧
      ∀ [NeZero p] (w : Formal (ZMod p)), w.eval V = 0 → ∀ i, w.eval (Y i) = 0 := by
  let E : Fin m × Fin j ≃ Fin (m*j) := Fintype.equivFinOfCardEq (by simp)
  let L : (Fin m → Vec j) →+ Vec (m*j) := AddMonoidHom.mk'
    (fun v l => v (E.symm l).1 (E.symm l).2) (by intro x y;rfl)
  let V := fun x => L (fun i => Y i x)
  refine ⟨V,⟨hm,?_,?_,?_⟩,?_⟩
  · intro x i
    exact ((h _).bound x _).trans (pow_le_pow_right₀ (by norm_num) hj)
  · intro i
    exact (h (E.symm i).1).character (E.symm i).2
  · intro _
    exact NearFour.PairProof.reg_mono ((pack_regular Y (fun i => (h i).regular)).map L) hm
  intro _ w hw i
  funext t
  have ht := congrFun hw (E (i,t))
  simpa only [Formal.eval_apply,Pi.zero_apply,V,L,AddMonoidHom.mk'_apply,
    E.symm_apply_apply] using ht

theorem clock (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
      ∀ {p m j : ℕ} [Fact (Nat.Prime p)], R ≤ p → j ≤ A*n → m*j ≤ A*n →
      ∀ Y : Fin m → ZMod p → Vec j, (∀ i, Lifts j (Y i)) →
      ∃ (s : ℕ) (V : ZMod p → Vec s), Lifts (C*n) V ∧ StableGrid (C*n) V ∧
        ∀ w : Formal (ZMod p), w.eval V = 0 → w.eval id = 0 ∧ ∀ i, w.eval (Y i) = 0 := by
  obtain ⟨C,hC,h⟩ := stable_grid (2*A) (by omega)
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p m j _ hp hj hm Y hY
  obtain ⟨W,hW,hkill⟩ := stack Y hY hj hm
  obtain ⟨W',hW',hcut⟩ := with_clock (Nat.mul_pos ha (by omega)) hW
  rw [← mul_assoc] at hW'
  obtain ⟨t,V,hV,hg,he⟩ := hR hp W' hW'
  refine ⟨_,V,hV,hg,?_⟩
  intro w hv
  have hh : w.eval W' = 0 := by
    funext i
    simpa only [Formal.eval_apply,he,Pi.zero_apply] using congrFun hv (i.castAdd t)
  obtain ⟨h₁,h₂⟩ := hcut w hh
  exact ⟨h₂,hkill w h₁⟩

#print axioms stack
#print axioms clock

end Cyclic.Orders.Joint.ScaledPair
end
