import OrdersGowersVariableRows
import OrdersLayersCochain
import OrdersMomentsCommonBase

/-! At weight zero all possible sums belong to one moderate alphabet.
After repair, the common integral box is valid on every cube, so the
exact form of the depth-zero theorem costs no further exceptions. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open VariableStep
open scoped Classical
set_option autoImplicit false

theorem terminal (k a b : ℕ) (hk : 2 ≤ k) : Terminal k a b := by
  obtain ⟨u,hu,repair⟩ := terminal_alphabet k a b (by omega)
  obtain ⟨v,hv,exact_box⟩ := common_zero_exact k hk
  let C := (k+1)*u*v + u
  have huc : u ≤ C := Nat.le_add_left _ _
  refine ⟨C,hu.trans huc,?_⟩
  intro L hL
  let n := L*2^k
  have hn : 2 ≤ n := hL.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hnu : 2 ≤ n^u := hn.trans (Nat.le_self_pow (by omega) _)
  have hn' : n ≤ L^(k+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
  have hsize : (n^u)^v ≤ L^C := by
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn' u) v).trans ?_
    rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hsize' : n^u ≤ L^C := (Nat.le_self_pow (by omega : v ≠ 0) _).trans hsize
  obtain ⟨P,hP⟩ := repair n hn
  refine ⟨P,?_⟩
  intro p _ hp η he hη g hg
  have hpos := (eps_pos L).le.trans he
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr huc) hpos
  obtain ⟨S,hs,hgood⟩ := alphabet hg
  obtain ⟨f,m,d,U,hd,hm,_,_,hex,hbox⟩ := hP hp g S hpos (hl.trans hη) hs hgood
  have hf := exact_box hnu hd U f hbox
  refine ⟨f,hf.mono hsize,m,hm.trans (Nat.pow_le_pow_right (by decide) hsize'),?_⟩
  exact (Cube.pr_mono (fun _ h => Ne.symm h)).trans (hex.trans hl)

#print axioms terminal
end Cyclic.Orders.Agreement
end
