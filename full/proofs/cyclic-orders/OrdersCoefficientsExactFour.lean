import OrdersCoefficientsExactFourRows
import OrdersCoefficientsExactFourCover
import OrdersFibreExactFour

/-! Relative quadratic spectral input, with the same frequency list
and both graph covers. The horizontal translate labels are never
adjoined as extra progression generators. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

lemma RowMass.restrict {p n L : ℕ} [NeZero p] {D S : ZMod p → Prop} {f : ZMod p → ℂ}
    {ξ : ZMod p → ZMod p} {P : Finset (ZMod p)}
    (h : RowMass n D f ξ P) (hle : n ≤ L) (hs : ∀ a, S a → D a) :
    RowMass L S f ξ P :=
  fun a ha => (eps_le hle).trans (h a (hs a ha))

theorem relative_graph_of_kernels (hk : Kernels) : RelativeGraph := by
  obtain ⟨k,_,hkernel⟩ := hk
  intro A ha
  let C := 12000*A + k*2*A + 9
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn p _ d hd f U P hf hp h
  have hAn : n ≤ A*n := Nat.le_mul_of_pos_left n ha
  have hA : 2 ≤ A*n := hn.trans hAn
  have hsize : d ≤ 2^(2*(A*n)) := by
    rw [two_mul,pow_add]
    rw [sq,← mul_assoc] at hd
    exact hd.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (hAn.trans Nat.lt_two_pow_self.le))
  obtain ⟨w,hw⟩ := hkernel (by omega) hsize U
  have hbox (x) (hx : x ∈ P) : InBox U (2*(A*n)) x := by
    obtain ⟨c,hc,he⟩ := hp x hx
    exact ⟨c,fun i => (hc i).trans (Nat.pow_le_pow_right (by decide) (by omega)),he⟩
  obtain ⟨D,ξ,hD,hξ⟩ := Spectral.select (by omega) hf h
  have hm := Spectral.many hf hD hξ hw hbox
  have he : 600*((2*(A*n)+1+2*(A*n))*4) ≤ C*n ∧ k*(2*(A*n))+9 ≤ C*n := by
    unfold C
    simp only [add_mul,mul_assoc]
    have h4 : A*(n*4) = 4*(A*n) := by ring
    omega
  obtain ⟨S,hs,hpr,hcover⟩ := Spectral.extract U D ξ (by omega) hm he.1 he.2
  exact ⟨S,ξ,hpr,hξ.restrict (by omega) hs,hcover⟩

theorem relative_graph : RelativeGraph := relative_graph_of_kernels kernels

#print RelativeGraph
#print RowMass
#print GraphCover
#check RowMass.test
#print axioms RowMass.test
#print axioms relative_graph
end Cyclic.Orders.NearFour.Exact
end
