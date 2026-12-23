import OrdersPartnersVariableHigh
import OrdersPartnersVariableCombine
import OrdersUnitsHigh

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Cube (values pr)
open Coefficients Denom.Exact Propagate

namespace Variable

def lowBits (k L : ℕ) := size k L + (L+2)*L + 2
def highBits (k a L : ℕ) := size k L + ((size k L)^a+2)*(size k L)^a
def total (k a L : ℕ) := k + L + 2^k * (lowBits k L + highBits k a L + 1)

lemma total_rate (k a : ℕ) : Rate (total k a) :=
  let h := size_rate k
  let l := (h.add ((Rate.self.add (Rate.const 2)).mul Rate.self)).add (Rate.const 2)
  let s := h.add (((h.pow a).add (Rate.const 2)).mul (h.pow a))
  ((Rate.const k).add Rate.self).add ((Rate.const (2^k)).mul ((l.add s).add (Rate.const 1)))

lemma subtract {k : ℕ} {H : Type} [AddCommGroup H] (g : H → ℝ)
    (T : H → H → ℝ) (F : Params k H → Word k → H → ℝ) (c : Params k H)
    (h : alt (fun w => g (slot w c)) = ∑ w, F c w (slot w c)) :
    alt (fun w => g (slot w c) - T (slot w c) (slot w c)) =
      ∑ u, Moments.sign u • Moments.diff u (residue F T u c) c := by
  rw [← show (∑ w, F c w (slot w c)) - alt (fun w => T (slot w c) (slot w c)) =
      ∑ u, Moments.sign u • Moments.diff u (residue F T u c) c from expansion_sub F T c,← h]
  simp only [alt,smul_sub,sum_sub_distrib]

theorem assemble (k j : ℕ) (hh : HighSingle k j) : VariableAssemble k j := by
  obtain ⟨a,_,hh⟩ := high k j hh
  obtain ⟨C,hC,hR⟩ := total_rate k a
  refine ⟨C,hC,?_⟩
  intro H _ _ L d η ε hL hd g S F T P hs hS hF ht hT hP hg hm
  have hu : L ≤ L^C := le_pow hC
  have hsize : 2 ≤ size k L := hL.trans (by
    unfold size
    exact (Nat.le_mul_of_pos_right L (by positivity : 0 < 2^k)).trans (by omega))
  have hres := catalog F T ⟨hs,hS⟩ hF ht hT
  obtain ⟨A,hA,h₁⟩ := low (e := j-1) hres.1 P k L
  obtain ⟨D,hD,h₂⟩ := hh (L := L) hsize hres P
  have hr := hR L hL
  unfold total at hr
  have hsmall : k+L ≤ L^C := by omega
  let _ : DecidableEq (H → ℝ) := fun _ _ => Classical.propDecidable _
  have hcat : Catalog (j-1) (L^C) (collect k (A ∪ D)) := by
    apply ((hA.union hD).collect k).mono
    change 2^k*(lowBits k L + highBits k a L + 1) ≤ _
    omega
  refine ⟨⟨values T,ht.trans (Nat.pow_le_pow_right (by decide) hu),?_,Cube.value_mem _⟩,
    d,hd.trans hu,P,fun i => (hP i).mono hu,_,hcat.1,hcat.2,?_⟩
  · intro f hf
    obtain ⟨x,rfl⟩ := source_value hf
    exact (hT x).mono hu
  refine Cube.pr_or_more hg (le_trans (Cube.pr_mono ?_) hm)
  rintro c ⟨he,hn⟩ hc
  apply hn
  rw [subtract g T F c he]
  apply Row.increase _ hsmall
  apply combine
  intro u
  have hx : residue F T u c ∈ values (Function.uncurry (residue F T)) :=
    Cube.value_mem (Function.uncurry (residue F T)) (u,c)
  rcases le_or_gt u.card j with hl|hl
  · exact (h₁ _ hx (hc u hl) c u).weaken subset_union_left
  exact (h₂ _ hx c u hl).weaken subset_union_right

end Variable

theorem variable_assemble (k j : ℕ) (hj : 1 ≤ j) (_hk : j+1 < k) : VariableAssemble k j :=
  Variable.assemble k j (high_single k j hj)

#print axioms variable_assemble

end Cyclic.Orders.Agreement
end
