import OrdersApexFlagLocal
import OrdersLayersExactFourProjection
import OrdersLowerFlagDefs
import OrdersCoordFlagDefs

/-! The outer skew radius fixes the block count. We ask for the
precision needed by that count, and only then choose the narrow kernel.
The final rate uses the square of the kernel constant for the box width. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour Gowers
open Sharp (eps)
open NearFour.Exact.Cubic (active_increase increase)
set_option autoImplicit false

namespace Assembly

theorem prepare {r : ℕ} (proj : Project r) (build : MakeProjected)
    (A S : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ t : ℕ, 2 ≤ t →
      ∀ {p m d : ℕ} [NeZero p] {f : ZMod p → ℂ} {γ : Fin m → ZMod p}
        {χ : Fin d → ZMod p} {Z : ZMod p → Vec m} {T : Tensor r m}
        {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p},
        d ≤ A*t^(r+1) → Packet (A*t^2) f γ χ Z T s E ξ →
        Nonempty (Projected (20*((A+B)*t^2)) (2^(B*t^(r+1))) γ χ Z
          (eps ((A+S)*t^2))) := by
  obtain ⟨B,hB,hproj⟩ := proj (A+S) (by omega)
  refine ⟨B,hB,?_⟩
  intro t ht p m d _ f γ χ Z T s E ξ hd h
  have hm := h.lifts.size.trans (Nat.mul_le_mul_right (t^2) (Nat.le_add_right A S))
  have hd' := hd.trans (Nat.mul_le_mul_right (t^(r+1)) (Nat.le_add_right A S))
  obtain ⟨u,hu,q,hq,⟨P⟩⟩ := hproj t ht hm hd' γ χ h.clock
  have hA' := Nat.mul_le_mul_right (t^2) (Nat.le_add_right A B)
  have hB' := Nat.mul_le_mul_right (t^2) (Nat.le_add_left B A)
  have hn : 2 ≤ (A+B)*t^2 :=
    ht.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) t).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  exact build hn (hu.trans hB') (hq.trans hB') (increase P hB') (h.lifts.mono hA') h.char

lemma absorb {a J n : ℕ} (h : a+8 ≤ J) (hn : 1 ≤ n) : a*n+8 ≤ J*n := by
  have he := Nat.mul_le_mul_right n h
  rw [add_mul] at he
  omega

lemma slots {m d A J t r : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (h : 2*A ≤ J)
    (hm : m ≤ A*t^2) (hd : d ≤ A*t^(r+1)) : m+d ≤ J*t^(r+1) := by
  have he := hm.trans (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 2 ≤ r+1)))
  refine (Nat.add_le_add he hd).trans ?_
  rw [← add_mul,← two_mul]
  exact Nat.mul_le_mul_right _ h

end Assembly

open Assembly

theorem ordinary_of (r : ℕ) (hr : 2 ≤ r) (aug : Augment r) (hall : Hall r)
    (proj : Project r) (build : MakeProjected) (prim : PrimitiveStatement r) :
    ProjectGraph r := by
  intro A₀ hA₀
  obtain ⟨A,h₀A,haug⟩ := aug A₀ hA₀
  have hA := hA₀.trans h₀A
  obtain ⟨S,hS,hhall⟩ := hall A hA
  obtain ⟨B,hB,hproj⟩ := prepare proj build A S hA
  obtain ⟨F,hF,hskew⟩ := hhall (accuracy r B) (by unfold accuracy; omega)
  let J := 2*A + S + (r+1).factorial + F + 40*(A+B) + 9
  obtain ⟨C,hC,narrowing⟩ := narrow_kernel_ge r J hr (by unfold J; omega)
  have hC₀ : 5 ≤ C := le_trans (by unfold J; omega) hC
  have hC₂ : C ≤ C^2 := Nat.le_self_pow (by decide) C
  refine ⟨C^2,by omega,?_⟩
  intro t ht
  obtain ⟨Q,hQ⟩ := haug t ht
  refine ⟨max Q (2^(J*t^2)+1),?_⟩
  intro p m d _ hp hd f γ χ Z T s E ξ hf hpack
  obtain ⟨m',γ',Z',T',pack,hst⟩ := hQ (le_of_max_le_left hp) hpack
  have hd' := hd.trans (Nat.mul_le_mul_right _ h₀A)
  obtain ⟨q,hq,hq',E',hsub,he,hs⟩ := hskew t ht hf hd' pack hst
  obtain ⟨P⟩ := hproj t ht hd' pack
  have hdim := slots (J := J) hr ht (by unfold J; omega) pack.lifts.size hd'
  have hp' : 2^(J*t^2) < p := le_of_max_le_right hp
  obtain ⟨e,he',V,w,hw,hdiv⟩ := divide (F := F) narrowing ht hq hq' hp'
    (by unfold J; omega) (by unfold J; omega) hdim γ' χ
  have hmono := eps_le (Nat.mul_le_mul_right (t^2) (Nat.le_add_left S A))
  have ht₂ : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  have ha : A*t^2+8 ≤ J*t^2 := absorb (by unfold J; omega) ht₂
  have hn : 20*((A+B)*t^2)+20*((A+B)*t^2)+8 ≤ J*t^2 := by
    have hu := absorb (a := 40*(A+B)) (J := J) (by unfold J; omega) ht₂
    rw [mul_assoc 40] at hu
    omega
  have hk := Nat.mul_le_mul_right (t^2) (hC.trans hC₂)
  have hb := Nat.mul_le_mul_right (t^2) (show S ≤ C^2 by
    exact le_trans (by unfold J; omega) (hC.trans hC₂))
  have hR : 5 ≤ C*t^2 := hC₀.trans (Nat.le_mul_of_pos_right _ ht₂)
  obtain ⟨y,G,L,hOrd,hBox⟩ := local_graph prim pack P hsub he
    (fun h hh l hl i x z hx hz => hs h hh i l x z hl (active_increase hx hmono)
      (fun j => (hz j).imp_right (fun hu => active_increase hu hmono)))
    (eps_pos _).le (Nat.one_le_pow _ _ (by decide))
    (error_small r B (Nat.one_le_pow (r+1) t (by omega))) ha hn hk hb hw hR hdiv
  exact ⟨P.k,e,P.freq,P.lift,y,G,L,E',V,he'.trans (Nat.mul_le_mul_right _ hC₂),hOrd,hBox⟩

#print axioms Assembly.prepare
#print axioms ordinary_of
end Cyclic.Orders.Flag
end
