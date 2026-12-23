import OrdersChartDyadic

/-! Estimates for the catalogue error and for the slope
correction in a scaled product. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart.Data
open Finset
open Sharp (eps)
open Catalogue (rate width count rate_width count_rate count_width width_succ)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k r v m : ℕ}

lemma defect_size (n m : ℕ) :
    Size (2*n+m+5) (Gradient.triple (width n+1) (2^(m+3))) := by
  have he (a : ℕ) (R : ℝ) : Gradient.triple a R = 3*(a:ℝ)^2*R := by
    unfold Gradient.triple Gradient.twice
    push_cast
    ring
  rw [he,width_succ]
  exact ((Size.three.mul ((Size.integer n).power 2)).mul (Size.dy (m+3))).up (by omega)

theorem graph_size (n m : ℕ) :
    Size (281*n+m+6) (graphError (width n+1) (detectSize n) (2^(m+3))) := by
  have h := defect_size n m
  unfold graphError detectSize
  exact (((Size.integer (93*n)).power 3).mul (h.add h)).up (by omega)

theorem gap_size {L : ℝ} (hL : 2^(2000000*n+m+100) ≤ L) :
    Enough (detectSize n) (width n+1) (2^(m+3)) L := by
  have h := defect_size n m
  have he := graph_size n m
  have hb := Size.integer (93*n)
  have hs := Catalogue.enough_at (Nat.one_le_pow (282*n) 2 (by decide)) he.nn
  have hcost := ((Size.limit.mul ((Size.integer (282*n)).power 605)).mul he).small hL
    (by omega)
  refine ⟨h.nn,(((hb.power 4).mul (Size.four.mul (h.add h))).small hL (by omega)),
    (Size.three.mul he).small hL (by omega),?_,he.nn⟩
  rw [mult_eq]
  exact ⟨hs.1,hs.2.1.trans hcost,hs.2.2.trans hcost⟩

theorem price_eq (r M : ℕ) (R : ℝ) :
    Gradient.price (Fin r) M R =
      3*(M:ℝ)^614*R + (48*(r:ℝ)+6)*(M:ℝ)^620*R := by
  unfold Gradient.price Rectify.loss Gradient.err Gradient.wide Gradient.three
    Gradient.triple Gradient.twice
  rw [Fintype.card_fin]
  push_cast
  ring

theorem price_size (hr : r ≤ 2^n) (m : ℕ) :
    Size (175122*n+m+14)
      (Gradient.price (Fin r) (mult (width n+1) (detectSize n))
        (graphError (width n+1) (detectSize n) (2^(m+3)))) := by
  rw [price_eq,mult_eq]
  have hh : Size 6 48 := ⟨by norm_num,by norm_num⟩
  have hm := Size.integer (282*n)
  have he := graph_size n m
  exact (((Size.three.mul (hm.power 614)).mul he).add
    ((((hh.mul (Size.num _ hr)).add Size.six).mul (hm.power 620)).mul he)).up (by omega)

#print axioms gap_size
#print axioms price_size
end Cyclic.Orders.Joint.Chart.Data
end
