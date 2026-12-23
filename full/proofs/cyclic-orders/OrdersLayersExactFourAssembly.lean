import OrdersLayersExactFourNarrow
import OrdersFibreExactFourNarrow
import OrdersCoordExactFour
import OrdersControlExactFour

/-! The skew denominator and second-slot radius come first. These fix
the block count and in turn the required first-slot accuracy. Neither
the retained edge density nor the chart dimension depends on that
last accuracy. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Gowers
open Sharp (eps)
set_option autoImplicit false
variable {p m r q : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {T : Tri m} {ρ σ σ' δ : ℝ} {z : Vec m}

lemma restrict_skew (h : SkewAt γ χ T q ρ σ δ z) (hle : σ' ≤ σ) :
    SkewAt γ χ T q ρ σ' δ z := fun _ _ hl hx => h _ _ hl (active_increase hx hle)

theorem primitive_of_charts (hh : Hall) (hb : BuildCharts) : Primitive := by
  intro A hA
  obtain ⟨S,hS,hall⟩ := hh A hA
  obtain ⟨B,hB,charts⟩ := prepare project hb A S hA
  obtain ⟨F,_,hF⟩ := hall (2*B+12) (by omega)
  let J := 2*A+S+F+400*(A+B)+12
  have hj : 4 ≤ J := by unfold J; omega
  obtain ⟨C,hC,narrowing⟩ := narrow_kernel_ge J (by omega)
  refine ⟨C,hj.trans hC,?_⟩
  intro t ht
  refine ⟨2^(J*t^8)+1,?_⟩
  intro p m r hp hbig f γ χ Z T s₁ s₂ E hf hr hpack
  obtain ⟨q,hq,hq',E',hs,he,h₁,h₂,h₃⟩ := hF t ht hf hr hpack
  obtain ⟨X⟩ := charts t ht hr hpack
  have hmt : m ≤ A*t^10 :=
    hpack.lifts.size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hd : m+r ≤ J*t^10 := by
    have hk := Nat.mul_le_mul_right (t^10) (show A+A ≤ J by unfold J; omega)
    rw [add_mul] at hk
    exact (Nat.add_le_add hmt hr).trans hk
  obtain ⟨e,he',V,w,hw,hv⟩ := narrow (F := F) narrowing ht hq hq' (p := p)
    (show 2^(J*t^8) < p from hbig) (by unfold J; omega) (by unfold J; omega) hd γ χ
  have ht8 : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  have hn : A*t^8+8 ≤ J*t^8 := by
    have ht' := Nat.mul_le_mul_right (t^8) (show A+8 ≤ J by unfold J; omega)
    rw [add_mul] at ht'
    omega
  have hk : S*t^8+100*((A+B)*t^8)*4 ≤ J*t^8 := by
    have ht' := Nat.mul_le_mul_right (t^8) (show S+400*(A+B) ≤ J by unfold J; omega)
    rw [add_mul,mul_assoc 400] at ht'
    omega
  have hrad : eps ((A+S)*t^8) ≤ eps (S*t^8) :=
    eps_le (Nat.mul_le_mul_right _ (by omega))
  refine ⟨e,he',V,w,hw,Selected.mono ?_ (Nat.mul_le_mul_right _ hC)⟩
  exact packet hpack X hs he
    (fun h hh' => restrict_skew (h₁ h hh') hrad)
    (fun h hh' => restrict_skew (h₂ h hh') hrad)
    (fun z hz => restrict_skew (h₃ z (active_increase hz hrad)) hrad)
    (eps_pos _).le (charge_le B (Nat.one_le_pow _ _ (by omega))) hn hk hv

theorem guarded_blocks (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [NeZero p], 2 ≤ n → ∀ {g : ZMod p → ℂ},
      Guarded (A*n) g → ∀ (a : ZMod p) (φ : ZMod p →+ ZMod p),
        Block (C*n^2) (C*n) (fun x => g (a+φ x)) :=
  block_of_guarded cubic_block A hA

#print axioms primitive_of_charts
#print axioms guarded_blocks
end Cyclic.Orders.NearFour.Exact.Cubic
end
