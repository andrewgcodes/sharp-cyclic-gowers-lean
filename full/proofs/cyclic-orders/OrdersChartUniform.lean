import OrdersChartTest

/-! The slope test in the scaled product metric. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open NearFour.Metric (Close)
variable [NeZero p] {Z : ZMod p → Vec r}
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ}
namespace Data
variable (A : Data n K C Z)

lemma side_le (i : Fin r) : side K C ‖A.axis i‖ ≤ inner (shifts K C A.axis) i := by
  have h := levels (K:=K) (C:=C) A.axis i
  refine h.ge.trans ?_
  apply le_trans (Nat.div_le_self _ _)
  exact Nat.div_le_self _ _

theorem test (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : B+1 ≤ K) (hB' : 1 ≤ B) (hn : 2^n ≤ K)
    (S : Finset (ZMod p)) (hS : Fintype.card (ZMod p) ≤ B*S.card)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ v, Realizes Z (x-y) v → ‖v‖ ≤ eps n → Z x-Z y=v)
    (g : Coeff r →+ G) (hg : ∀ x ∈ S, ∀ y ∈ S, A.coarse x = A.coarse y →
      Close π R (g (A.fine x) - g (A.fine y)))
    (h : Rectify.Long π L) (hR : 0 ≤ R) (hL : (B:ℝ)^4*(4*R) ≤ L)
    (hD : 3*((B:ℝ)^3*R) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B^3 ∧ ∀ i,
      Close π ((B:ℝ)^3*R / side K C ‖A.axis i‖)
        (q • g (A.trim (Pi.single i 1))) := by
  obtain ⟨q,hq,hq',hh⟩ := Rectify.uniform_axes h hB' hR hL hD (g.comp A.trim)
    (A.at_step hK hC hr hB hn S hS hs g hg)
  refine ⟨q,hq,hq',fun i => ?_⟩
  have hi := wide hK hC A.pos i
  rw [levels] at hi
  have hp : 1 ≤ side K C ‖A.axis i‖ := (show 1 ≤ scalar K from
    Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))).trans hi
  have h₀ := (hh i (hp.trans (A.side_le i))).mono (div_le_div_of_nonneg_left
    (by positivity) (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (A.side_le i)))
  rw [AddMonoidHom.comp_apply] at h₀
  convert h₀ using 1
  congr! 5

#print axioms test
end Data
end Cyclic.Orders.Joint.Chart
end
