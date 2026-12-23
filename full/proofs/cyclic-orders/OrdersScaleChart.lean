import OrdersScaleBasis

/-! Transport the simultaneous lattice test to the scaled
product. Every compressed slope has zero long components. -/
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
open Cyclic.Orders.Joint.Scale (columns bundle evaluate)
variable [NeZero p] {Z : ZMod p → Vec r}
  {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {R L : ℝ}
namespace Data
variable (A : Data n K C Z)

def weight (i : Fin r) := side K C ‖A.axis i‖
def pack (f : Coeff r →+ G) := columns (f.comp A.trim)

lemma weight_pos (hK : 2 ≤ K) (hC : K^7 ≤ C) (i : Fin r) :
    1 ≤ A.weight i := by
  have hi := wide hK hC A.pos i
  rw [levels] at hi
  exact (show 1 ≤ scalar K from Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))).trans hi

lemma pack_apply (f : Coeff r →+ G) (x : ZMod p) :
    evaluate (A.fine x) (A.pack f) = f (A.fine x) := by
  rw [pack,Joint.Scale.expand,AddMonoidHom.comp_apply,A.trim_fine]

lemma difference_le (x y : ZMod p) (i : Fin r) :
    ((A.fine x - A.fine y) i).natAbs ≤ (2*(K^2)^10)*A.weight i := by
  rw [Pi.sub_apply,mul_assoc]
  have hx := A.parts.small x i
  have hy := A.parts.small y i
  unfold fine weight
  unfold extent at hx hy
  omega

theorem packed_test (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : B+1 ≤ K) (hB' : 1 ≤ B) (hn : 2^n ≤ K)
    (S : Finset (ZMod p)) (hS : Fintype.card (ZMod p) ≤ B*S.card)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ v, Realizes Z (x-y) v → ‖v‖ ≤ eps n → Z x-Z y=v)
    (g : Coeff r →+ G) (hg : ∀ x ∈ S, ∀ y ∈ S, A.coarse x = A.coarse y →
      Close π R (g (A.fine x) - g (A.fine y)))
    (h : Rectify.Long π L) (hR : 0 ≤ R) (hL : (B:ℝ)^4*(4*R) ≤ L)
    (hD : 3*((B:ℝ)^3*R) ≤ L) :
    Rectify.Admissible (bundle π A.weight) (B^3) ((B:ℝ)^3*R) (A.pack g) := by
  obtain ⟨q,hq,h₁,h₂⟩ := A.test hK hC hr hB hB' hn S hS hs g hg h hR hL hD
  refine ⟨q,hq,h₁,(Joint.Scale.entries (A.weight_pos hK hC) (by positivity)).mpr ?_⟩
  intro i
  rw [Pi.smul_apply,pack,columns,AddMonoidHom.comp_apply]
  convert h₂ i using 1
  all_goals congr! 9

#print axioms packed_test
end Data
end Cyclic.Orders.Joint.Chart
end
