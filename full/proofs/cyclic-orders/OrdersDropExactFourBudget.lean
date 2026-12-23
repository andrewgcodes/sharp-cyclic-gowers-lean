import OrdersDropExactFourKernel
import OrdersShortNearFourWidths

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Kernel
open Module
open U3.Short (Inside box box_finite asMem asMem_val K mem_K)
variable {ι : Type} [Fintype ι] {R : ℝ} {p m r n d : ℕ} {a : ι} {L : Submodule ℤ (ι → ℤ)}


def exponent (A c : ℕ) := 2*(c*(1+A)+1)+2
def total (A c : ℕ) := exponent A c*(2*c) + (c+4)*c + c
def stretch (c n : ℕ) := 3*2^(c*n+1)

variable {A c s : ℕ}

lemma rank_bits (hn : 2 ≤ n) (hd : d ≤ A*n^2) (hr : r ≤ c*(n+d)) :
    2*(r+1) ≤ 2^(exponent A c*n) := by
  let j := 2*(c*(1+A)+1)
  have h : n+d ≤ (1+A)*n^2 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.le_self_pow (by decide) _) hd
  have h₁ : r ≤ c*(1+A)*n^2 := (hr.trans (Nat.mul_le_mul_left _ h)).trans_eq (by ring)
  have h₂ : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ j*n^2 := by unfold j;linarith only [h₁,h₂]
    _ ≤ 2^j*(2^n)^2 := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change j+n*2 ≤ (j+2)*n
      rw [add_mul]
      linarith only [Nat.le_mul_of_pos_right j (by omega : 0 < n)]

lemma stretch_bits (hn : 2 ≤ n) (c : ℕ) : 2*stretch c n ≤ 2^((c+4)*n) := by
  calc
    _ ≤ 2^3*2^(c*n+1) := by unfold stretch; rw [← mul_assoc];gcongr;decide
    _ ≤ _ := by
      rw [←pow_add,add_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma product_cost (hn : 2 ≤ n) (hd : d ≤ A*n^2) (hr : r ≤ c*(n+d))
    (hs : s ≤ c*(n+d)) {B : ℕ} (hB : B ≤ 2^(c*n*(n+d))) :
    (2*(r+1))^(2*r) * ((2*stretch c n)^s*B) ≤ 2^(n*(total A c*(n+d))) := by
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (rank_bits hn hd hr) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (stretch_bits hn c) _) hB)) ?_
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hx := Nat.mul_le_mul_left (exponent A c*n) (Nat.mul_le_mul_left 2 hr)
  have hy := Nat.mul_le_mul_left ((c+4)*n) hs
  unfold total
  linarith only [hx,hy]

lemma get_widths (p : ℕ) (hn : 2 ≤ n) (hR : 0 < R) (hd : d ≤ A*n^2)
    (hr : finrank ℤ L ≤ c*(n+d))
    (hc : (box (K p a L) R).ncard ≤ 2^(c*n*(n+d))) :
    let M := generated p a L ((2:ℝ)^(c*n+1)*R)
    let r := finrank ℤ M
    ∃ (f : M →ₗ[ℤ] (Fin r → ℤ)) (W : Fin r → ℕ),
      Function.Injective f ∧ r ≤ c*(n+d) ∧
      (∏ i, (1+W i)) ≤ 2^(n*(total A c*(n+d))) ∧
      ∀ x : M, Inside (3*((2:ℝ)^(c*n+1)*R)) x.val → ∀ i, (f x i).natAbs ≤ W i := by
  let M := generated p a L ((2:ℝ)^(c*n+1)*R)
  have hK := (U3.Short.K_rank p a L).trans hr
  have hM : M ≤ K p a L := gen_le
  have hdim := (Submodule.finrank_mono hM).trans hK
  obtain ⟨f,W,hf,hw,he⟩ := Width.widths_at (finBasis ℤ M).equivFun
    (show 0 < 3*((2:ℝ)^(c*n+1)*R) by positivity) gen_span
  refine ⟨f,W,hf,hdim,hw.trans ?_,he⟩
  refine le_trans (Nat.mul_le_mul_left _ ?_) (product_cost hn hd hdim hK hc)
  have hm : 0 < stretch c n := by unfold stretch; positivity
  refine le_trans ?_ (dilation (K p a L) hm R)
  refine Set.ncard_le_ncard ?_ (box_finite _ _)
  exact fun x hx => ⟨hM hx.1, fun i => (hx.2 i).trans_eq (by
    unfold stretch
    push_cast
    ring)⟩

end Kernel
end Cyclic.Orders.NearFour.Exact
end
