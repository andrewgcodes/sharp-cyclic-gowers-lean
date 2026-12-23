import OrdersFibreExactFourKernelDefs

/-! Moving either variable of the product kernel over an arbitrary finite
grid. The error is independent of both cardinalities. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.WeylGrid
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p m n L : ℕ} [NeZero p] {U : Fin m → ZMod p} {w : ZMod p → ℝ}

def avg (w : ZMod p → ℝ) (f : ZMod p → ℂ) := 𝔼 x, (w x:ℂ) * f x

def pair (w : ZMod p → ℝ) (F : ZMod p → ZMod p → ℂ) :=
  avg w (fun x => avg w (F x))

lemma avg_sub (w : ZMod p → ℝ) (f g : ZMod p → ℂ) :
    avg w f - avg w g = avg w (fun x => f x - g x) := by
  simp only [avg,mul_sub,expect_sub_distrib]

lemma avg_expect {ι : Type} [Fintype ι] (w : ZMod p → ℝ) (f : ZMod p → ι → ℂ) :
    avg w (fun x => 𝔼 i, f x i) = 𝔼 i, avg w (fun x => f x i) := by
  simp only [avg,mul_expect]
  rw [expect_comm]

lemma pair_expect {ι : Type} [Fintype ι] (w : ZMod p → ℝ) (F : ZMod p → ZMod p → ι → ℂ) :
    pair w (fun x y => 𝔼 i, F x y i) = 𝔼 i, pair w (fun x y => F x y i) := by
  simp only [pair,avg_expect]

lemma avg_norm (hw : Kernel U n L w) {f : ZMod p → ℂ} {b : ℝ} (hf : ∀ x, ‖f x‖ ≤ b) :
    ‖avg w f‖ ≤ b := by
  unfold avg
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  calc
    _ ≤ 𝔼 x, w x * b := by
      refine expect_le_expect fun x _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos x)]
      exact mul_le_mul_of_nonneg_left (hf x) (hw.pos x).le
    _ = b := by rw [← expect_mul,hw.mean,one_mul]

lemma avg_leak (hw : Kernel U n L w) {f : ZMod p → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, Bohr U (eps n) x → ‖f x‖ ≤ b) :
    ‖avg w f‖ ≤ b + eps n := by
  unfold avg
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  calc
    _ ≤ 𝔼 x, (w x * b + if Bohr U (eps n) x then 0 else w x) := by
      refine expect_le_expect fun x _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos x)]
      by_cases h : Bohr U (eps n) x
      · rw [if_pos h,add_zero]
        exact mul_le_mul_of_nonneg_left (hg x h) (hw.pos x).le
      · rw [if_neg h]
        exact (mul_le_of_le_one_right (hw.pos x).le (hf x)).trans
          (le_add_of_nonneg_left (mul_nonneg (hw.pos x).le hb))
    _ ≤ _ := by
      rw [expect_add_distrib,← expect_mul,hw.mean,one_mul]
      exact add_le_add le_rfl hw.leakage

lemma avg_shift (hw : Kernel U n L w) {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {s : ZMod p} (hs : Bohr U (eps L) s) :
    ‖avg w f - avg w (fun x => f (x+s))‖ ≤ eps n := by
  have hx : avg w f = 𝔼 x, (w (x+s):ℂ) * f (x+s) :=
    (Fintype.expect_equiv (Equiv.addRight s) _ (fun x => (w x:ℂ) * f x) (fun x => rfl)).symm
  rw [hx, avg,← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  apply le_trans _ (hw.l1 s hs)
  refine expect_le_expect fun x _ => ?_
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

lemma pair_shift (hw : Kernel U n L w) {F : ZMod p → ZMod p → ℂ}
    (hF : ∀ x y, ‖F x y‖ ≤ 1) {s t : ZMod p} (hs : Bohr U (eps L) s)
    (ht : Bohr U (eps L) t) :
    ‖pair w F - pair w (fun x y => F (x+s) (y+t))‖ ≤ eps n + eps n := by
  let M := pair w (fun x y => F (x+s) y)
  rw [← sub_add_sub_cancel (pair w F) M]
  apply (norm_add_le _ _).trans
  refine add_le_add (avg_shift hw (f:=fun x => avg w (F x)) (fun x => avg_norm hw (hF x)) hs) ?_
  unfold M pair
  rw [avg_sub]
  exact avg_norm hw (fun x => avg_shift hw (hF (x+s)) ht)

variable {I J : ℕ} [NeZero I] [NeZero J]

def grid (X : Fin I → ZMod p) (Y : Fin J → ZMod p) (F : ZMod p → ZMod p → ℂ)
    (x y : ZMod p) : ℂ := 𝔼 i, 𝔼 j, F (x+X i) (y+Y j)

omit [NeZero p] in
lemma grid_norm {X : Fin I → ZMod p} {Y : Fin J → ZMod p} {F : ZMod p → ZMod p → ℂ}
    (hF : ∀ x y, ‖F x y‖ ≤ 1) (x y : ZMod p) : ‖grid X Y F x y‖ ≤ 1 := by
  unfold grid
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty
    (fun i _ => (RCLike.norm_expect_le (K:=ℂ)).trans
      (expect_le univ_nonempty (fun j _ => hF _ _))))

lemma grid_error (hw : Kernel U n L w) {F : ZMod p → ZMod p → ℂ}
    (hF : ∀ x y, ‖F x y‖ ≤ 1) {X : Fin I → ZMod p} {Y : Fin J → ZMod p}
    (hX : ∀ i, Bohr U (eps L) (X i)) (hY : ∀ j, Bohr U (eps L) (Y j)) :
    ‖pair w F - pair w (grid X Y F)‖ ≤ eps n + eps n := by
  have he : pair w (grid X Y F) =
      𝔼 i, 𝔼 j, pair w (fun x y => F (x+X i) (y+Y j)) := by
    unfold grid
    simp only [pair_expect]
  rw [he]
  have hs {ι : Type} [Fintype ι] [Nonempty ι] (a : ℂ) (f : ι → ℂ) :
      a - (𝔼 i, f i) = 𝔼 i, (a - f i) := by rw [expect_sub_distrib,Fintype.expect_const]
  simp_rw [hs]
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  refine expect_le univ_nonempty fun i _ => ?_
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  exact expect_le univ_nonempty fun j _ => pair_shift hw hF (hX i) (hY j)

theorem grid_compare (hw : Kernel U n L w) {F : ZMod p → ZMod p → ℂ}
    (hF : ∀ x y, ‖F x y‖ ≤ 1) {X : Fin I → ZMod p} {Y : Fin J → ZMod p}
    (hX : ∀ i, Bohr U (eps L) (X i)) (hY : ∀ j, Bohr U (eps L) (Y j))
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ x y, Bohr U (eps n) x → Bohr U (eps n) y →
      ‖grid X Y F x y‖ ≤ b) : ‖pair w F‖ ≤ b + 4 * eps n := by
  have hn : 0 ≤ eps n := by unfold eps; positivity
  have h : ‖pair w (grid X Y F)‖ ≤ b + eps n + eps n :=
    avg_leak hw (add_nonneg hb hn) (fun x => avg_norm hw (grid_norm hF x))
      (fun x hx => avg_leak hw hb (grid_norm hF x) (fun y hy => hg x y hx hy))
  have e' := norm_le_norm_sub_add (pair w F) (pair w (grid X Y F))
  linarith only [h,e',grid_error hw hF hX hY]

#print axioms grid_compare
end Cyclic.Orders.NearFour.Exact.WeylGrid
end
