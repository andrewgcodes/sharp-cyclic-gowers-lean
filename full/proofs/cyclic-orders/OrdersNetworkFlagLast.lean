import OrdersNetworkFlagIteration
import OrdersDropFlagFourier

/-! Make the remaining axis explicit. In the forward-difference
convention the Fourier coefficients in that axis are exactly the
squared masses used by the induction. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]
namespace BoxSmooth

lemma avg_cons (f : ZMod p → ℂ) (t : ZMod p) (h : X p r) :
    avg f (Fin.cons t h : X p (r+1)) = autocorr (der f h) t := by
  rw [avg,autocorr]
  apply expect_congr rfl
  intro x _
  unfold der corner
  rw [prod_vertices_succ,map_prod]
  congr 1
  · apply prod_congr rfl
    intro u _
    have hu : u.card ≤ r := (card_le_univ u).trans_eq (Fintype.card_fin _)
    rw [vertex_cons,card_map,show r+1-u.card=r-u.card+1 by omega,twist_succ]
  · apply prod_congr rfl
    intro u _
    rw [vertex_cons_insert,card_insert_of_notMem (zero_notMem_succ _),card_map,
      Nat.add_sub_add_right]

def joint (w : Fin r → ZMod p → ℝ) (g : X p r → ℂ) (x : X p r) :=
  𝔼 y, (density w y : ℂ) * g (x+y)

omit [NeZero p] in
lemma density_cons (w : Fin r → ZMod p → ℝ) (u : ZMod p → ℝ)
    (y : X p r) (t : ZMod p) :
    density (Fin.cons u w) (Fin.cons t y) = u t * density w y := by
  simp only [density,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

omit [NeZero p] in
lemma add_cons (x y : X p r) (t z : ZMod p) :
    (Fin.cons t x + Fin.cons z y : X p (r+1)) = Fin.cons (t+z) (x+y) := by
  funext i
  cases i using Fin.cases <;> simp only [Pi.add_apply,Fin.cons_zero,Fin.cons_succ]

lemma estimate_hat (w : Fin r → ZMod p → ℝ) (u : ZMod p → ℝ)
    (f : ZMod p → ℂ) (h : X p r) (ξ : ZMod p) :
    hat (fun t => joint (Fin.cons u w) (avg f) (Fin.cons t h)) ξ =
     (𝔼 z, (u z:ℂ) * chi ξ z) * (conv w univ (spec f) h ξ:ℂ) := by
  have hu (y : X p r) : select univ y = y := by funext i;simp [select]
  have hs (g : ZMod p → ℂ) (z : ZMod p) :
      (𝔼 t, autocorr g (t+z) * conj (chi ξ t)) = (‖hat g ξ‖^2:ℝ) * chi ξ z := by
    have e := Cluster.shift (autocorr g) z ξ
    rw [hat_autocorr] at e
    exact e
  have he (t : ZMod p) :
      joint (Fin.cons u w) (avg f) (Fin.cons t h) =
        𝔼 z, 𝔼 y, (u z:ℂ) * (density w y:ℂ) * autocorr (der f (h+y)) (t+z) := by
    unfold joint
    rw [expect_cons]
    simp only [density_cons,add_cons,avg_cons,Complex.ofReal_mul]
  rw [hat]
  simp only [he,expect_mul,conv,hu,spec,Complex.ofReal_expect,Complex.ofReal_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm,mul_expect]
  apply expect_congr rfl
  intro y _
  simp_rw [mul_assoc _ (autocorr _ _),← mul_expect,hs]
  ring

#print axioms estimate_hat
end BoxSmooth
end Cyclic.Orders.Flag
end
