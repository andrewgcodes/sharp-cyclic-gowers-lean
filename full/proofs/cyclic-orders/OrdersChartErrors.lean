import OrdersChartLosses

/-! The interpolation order and radius both have linear bit
costs. The coefficient bound is independent of the cutoff. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart.Data
open Finset
open Sharp (eps)
open Catalogue (rate width count rate_width count_rate count_width width_succ)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k r v m : ℕ}

def laterBase (n : ℕ) := 2^(94*n)

def finalRadius (n r m : ℕ) :=
  tolerance r (laterBase n) (width n+1) (detectSize n) (2^(m+3))

lemma tol_size (hr : r ≤ 2^n) (m : ℕ) :
    Size (177004*n+m+16) (finalRadius n r m) := by
  have hm := price_size hr m
  have ha : Size (1880*n+1) ((↑(2*(laterBase n^2)^10:ℕ):ℝ)) := by
    rw [laterBase,← pow_mul _ (94*n) 2,← pow_mul,← pow_succ',show 94*n*2*10=1880*n by omega]
    exact Size.integer _
  have hb : Size (173430*n) (Gradient.height (mult (width n+1) (detectSize n)):ℝ) := by
    rw [mult_eq,height_eq,show 615*(282*n) = 173430*n by omega]
    exact Size.integer _
  have hh : Size n ((width n+1:ℕ):ℝ) := by rw [width_succ];exact Size.integer _
  exact ((hh.mul ((Size.num _ hr).mul (ha.mul hm))).add
    (hb.mul (Size.dy (m+3)))).up (by omega)

lemma order_size (n : ℕ) :
    Size (173431*n) (size (width n+1) (detectSize n):ℝ) := by
  rw [size_eq]
  exact Size.integer _

lemma divisor_size (hr : r ≤ 2^n) :
    Size (81*n+11) (2*(divisor r (precisionSize n):ℝ)) := by
  have h := Size.integer (40*n+4)
  have h₁ : Size (40*n+5) ((precisionSize n+1:ℕ):ℝ) := by
    apply Size.num
    rw [precisionSize,show 40*n+5=40*n+4+1 by omega,pow_succ _ (40*n+4)]
    have hp : 0 < 2^(40*n+4) := by positivity
    omega
  rw [divisor,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact (Size.two.mul (((Size.two.mul h₁).mul (Size.num _ hr)).mul h)).up (by omega)

lemma prod_size (n : ℕ) :
    let M := size (width n+1) (detectSize n)
    Size (346902*n+4) (((M*M)*precisionSize n:ℕ):ℝ) := by
  intro M
  rw [Nat.cast_mul,Nat.cast_mul]
  exact (((order_size n).mul (order_size n)).mul (Size.integer (40*n+4))).up (by omega)

theorem final_precision {L : ℝ} (hr : r ≤ 2^n) (hL : 2^(2000000*n+m+100) ≤ L) :
    Precision (size (width n+1) (detectSize n)) (precisionSize n)
      (finalRadius n r m) L := by
  have h := (order_size n).twice (tol_size hr m)
  have h₀ := prod_size n
  refine ⟨(tol_size hr m).nn,?_,((h₀.power 4).mul (Size.four.mul h)).small hL (by omega),
    (Size.three.mul ((h₀.power 3).mul h)).small hL (by omega)⟩
  rw [size_eq]
  exact Nat.one_le_pow _ _ (by decide)

theorem final_error (hr : r ≤ 2^n) (m : ℕ) :
    Size (1500000*n+m+50) (boxPrice (size (width n+1) (detectSize n)) (precisionSize n)
      r (finalRadius n r m)) := by
  have h := (order_size n).twice (tol_size hr m)
  exact ((((prod_size n).power 3).mul h).mul (divisor_size hr)).up (by omega)

#print axioms final_precision
#print axioms final_error
end Cyclic.Orders.Joint.Chart.Data
end
