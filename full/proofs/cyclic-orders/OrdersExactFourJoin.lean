import OrdersNearFourDyadic
import OrdersApexNearFourProduct
import OrdersApexExactFourRelative
import OrdersGowersExactFourGoal
import OrdersLayersExactFour
import OrdersNetworkExactFourReturn

/-! A single witness. Only the active lattice directions enter
the cubic factor. The full band is passed to the quadratic result. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

theorem real_four (hm : Measured) (hq : QuadraticReturn) : RealRate 8 16 := by
  intro A ha
  obtain ⟨B,hB,meas⟩ := hm A ha
  obtain ⟨C,hC,prim⟩ := Cubic.primitive B hB
  obtain ⟨J,hJ,cubic⟩ := Cubic.guarded_blocks C (by omega)
  let H := C^2+12*C
  obtain ⟨K,hK,quad⟩ := hq H (by unfold H;omega)
  let F := J+K
  let R := F+F+1
  refine ⟨R,by unfold R;omega,fun t ht => ?_⟩
  let n := t^8
  have hn : 2 ≤ n := ht.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  obtain ⟨P₁,h₁⟩ := meas t ht
  obtain ⟨P₂,h₂⟩ := prim t ht
  obtain ⟨P₃,h₃⟩ := quad n hn
  refine ⟨max P₁ (max P₂ P₃),?_⟩
  intro p _ hp f hf hu
  obtain ⟨hp₁,hp'⟩ := max_le_iff.mp hp
  obtain ⟨hp₂,hp₃⟩ := max_le_iff.mp hp'
  obtain ⟨m,r,γ,χ,Z,T,s₁,s₂,E,hr,hpkt⟩ := h₁ hp₁ f hf hu
  obtain ⟨d,hd,U,w,hw,hs⟩ := h₂ hp₂ hf hr hpkt
  have hn' : 4 ≤ C*n := hC.trans (Nat.le_mul_of_pos_right C (by omega))
  obtain ⟨g,a,P,hg,hbox,hbdd,hmass⟩ := Cubic.spectral_return hn' hf hw hs
  have hsize : d ≤ H*n^2 := by
    unfold n
    rw [← pow_mul]
    exact hd.trans (Nat.mul_le_mul (by unfold H;omega)
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have hh (x) (hx : x ∈ P) : InBox U (H*n) x := by
    obtain ⟨z,hz,he⟩ := hbox x hx
    exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (Nat.le_add_right ..))),he⟩
  have hle : 12*(C*n) ≤ H*n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (Nat.le_add_left ..)
  obtain ⟨v,hv,hv',hc⟩ := h₃ hp₃ hsize _ U P hbdd hh ((eps_le hle).trans hmass)
  let u := fun x => conj (g (a+x))
  have hu' : Bdd u := fun x => by unfold u;rw [Complex.norm_conj]; exact hg.1 _
  have he : Block (J*n^2) (J*n) u := by
    apply Block.conj (g := fun x : ZMod p => g (a+x))
    exact cubic hn hg a (AddMonoidHom.id (ZMod p))
  have hJ' : J ≤ F := Nat.le_add_right ..
  have hK' : K ≤ F := Nat.le_add_left ..
  have hU : Block (F*n^2) (F*n) u :=
    Block.mono he (Nat.mul_le_mul_right _ hJ') (Nat.mul_le_mul_right _ hJ')
  have hV : Block (F*n^2) (F*n) v :=
    Block.mono hv (Nat.mul_le_mul_right _ hK') (Nat.mul_le_mul_right _ hK')
  have hh' : Block (F*n^2+F*n^2) (F*n+1) (fun x => u x*v x) :=
    Block.mul (g := u) (h := v) hU hV hu' hv'
  refine ⟨fun x => u x * v x,?_,?_,?_⟩
  · apply Block.mono (g := fun x => u x*v x) hh'
    · rw [← add_mul,show t^16 = n^2 from pow_mul t 8 2]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    · change F*n+1 ≤ (F+F+1)*n
      rw [add_mul (F+F) 1 n,one_mul,add_mul F F n]
      omega
  · intro x
    rw [norm_mul]
    exact mul_le_one₀ (hu' x) (norm_nonneg _) (hv' x)
  apply (eps_le (Nat.mul_le_mul_right n (show K ≤ R by unfold R; omega))).trans
  simpa only [corr,u,mul_assoc] using hc

theorem dyadic_four (hm : Measured) (hq : QuadraticReturn) : Dyadic 8 16 :=
  dyadic_rate (complex_rate (real_four hm hq))

#print axioms real_four
#print axioms dyadic_four
end Cyclic.Orders.NearFour.Exact
end
