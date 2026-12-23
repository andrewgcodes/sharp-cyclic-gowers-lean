import OrdersModelCube
import SharpShortWindow

/-! A positive Fourier window for arbitrary orders. The geometric
input is just constancy of the cube product on the window. No global
bound on the tested function is needed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open Sharp (Grid char char_add char_mul_conj norm_char)
open Sharp.Obstruction (centered)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r s : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

namespace Positive
open Sharp.Obstruction.Window (W w weight weight_sum weight_nonneg W_expansion W_mean)

lemma modulation (hs : 2 ≤ s) (α : H →+ Grid p r) (k : Grid p r) (f : H → ℂ) :
    Gowers.U s (fun x => char k (α x) * f x) = Gowers.U s f := by
  cases s with
  | zero => omega
  | succ d =>
    have hd : 0 < d := by omega
    have he (t : H) : Gowers.delta t (fun x => char k (α x) * f x) =
        fun x => conj (char k (α t)) * Gowers.delta t f x := by
      funext x
      simp only [Gowers.delta,map_add,char_add,map_mul]
      linear_combination conj (char k (α t)) * f x * conj (f (x+t)) * char_mul_conj k (α x)
    apply (pow_left_inj₀ (Gowers.U_nonneg _ _) (Gowers.U_nonneg _ _)
      (show (2:ℕ)^(d+1) ≠ 0 by positivity)).mp
    rw [Gowers.U_succ hd,Gowers.U_succ hd]
    simp only [he,Gowers.U_const_mul,Complex.norm_conj,norm_char,one_mul]

theorem contract (hs : 2 ≤ s) (α : H →+ Grid p r) (f : H → ℂ) :
    Gowers.U s (fun x => (W (α x) : ℂ) * f x) ≤ Gowers.U s f := by
  let g := fun k : Grid p r => fun x => (weight k : ℂ) * (char k (α x) * f x)
  have he (x) : (W (α x) : ℂ) * f x = ∑ k, g k x := by
    rw [W_expansion,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [he]
  refine (Gowers.U_sum s g).trans_eq ?_
  simp only [g,Gowers.U_const_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _),
    modulation hs,← sum_mul,weight_sum,one_mul]

omit [Fintype H] in
lemma weighted_cube (α : H →+ Grid p r) (f : H → ℂ) (h : Fin s → H) (x : H)
    (hc : (∀ v : Vertex s, ∀ i, w (α (Gowers.vertex h x v) i) ≠ 0) →
      Gowers.cube (fun _ : Vertex s => f) h x = 1) :
    Gowers.cube (fun _ : Vertex s => fun y => (W (α y) : ℂ) * f y) h x =
      Gowers.cube (fun _ : Vertex s => fun y => (W (α y) : ℂ)) h x := by
  have he : Gowers.cube (fun _ : Vertex s => fun y => (W (α y) : ℂ) * f y) h x =
      Gowers.cube (fun _ : Vertex s => fun y => (W (α y) : ℂ)) h x *
        Gowers.cube (fun _ : Vertex s => f) h x := by
    simp only [Gowers.cube,Gowers.twist_mul,prod_mul_distrib]
  rw [he]
  by_cases hu : ∀ v : Vertex s, ∀ i, w (α (Gowers.vertex h x v) i) ≠ 0
  · rw [hc hu,mul_one]
  push Not at hu
  obtain ⟨v,i,hv⟩ := hu
  have hz : W (α (Gowers.vertex h x v)) = 0 := prod_eq_zero (mem_univ i) hv
  have ht : Gowers.cube (fun _ : Vertex s => fun y => (W (α y) : ℂ)) h x = 0 :=
    prod_eq_zero (mem_univ v) (by simp only [hz,Complex.ofReal_zero,Gowers.twist_zero])
  rw [ht,zero_mul]

theorem lower (hs : 2 ≤ s) (α : H →+ Grid p r) (f : H → ℂ)
    (hc : ∀ h : Fin s → H, ∀ x, (∀ v : Vertex s, ∀ i, w (α (Gowers.vertex h x v) i) ≠ 0) →
      Gowers.cube (fun _ : Vertex s => f) h x = 1) :
    (1/4:ℝ)^r ≤ Gowers.U s f := by
  have hm := Gowers.U_mean_le s (fun x => (W (α x) : ℂ))
  rw [← Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs] at hm
  have he : Gowers.U s (fun x => (W (α x) : ℂ) * f x) = Gowers.U s (fun x => (W (α x) : ℂ)) := by
    unfold Gowers.U Gowers.mixed
    simp_rw [fun h x => weighted_cube α f h x (hc h x)]
  exact (W_mean α).trans ((le_abs_self _).trans (hm.trans (he.ge.trans (contract hs α f))))

end Positive

theorem window_lower_map (hs : 2 ≤ s) (hp : Odd p) (α : H →+ Grid p r) (f : H → ℂ)
    (hc : ∀ (h : Fin s → H) (x : H),
      (∀ w : Vertex s, ∀ i : Fin r,
        |centered (fun j => ((α (Gowers.vertex h x w) j).val:ℝ)/p) i| < 1/4) →
      Gowers.cube (fun _ : Vertex s => f) h x = 1) : (1/4:ℝ)^r ≤ Gowers.U s f := by
  refine Positive.lower hs α f (fun h x hh => hc h x (fun w i => ?_))
  have hk : (p:ℝ)*(1/(p:ℝ)) = ↑(1:ℤ) := by
    rw [mul_one_div,div_self (by exact_mod_cast NeZero.ne p),Int.cast_one]
  have hw := Sharp.Obstruction.Window.centered_small hp (α (Gowers.vertex h x w) i) hk
    (by rw [Int.cast_one,one_mul]; exact hh w i)
  simp only [mul_one_div] at hw
  exact hw

theorem window_lower (hs : 2 ≤ s) (hp : Odd p) (a : Vec r)
    (ha : integral ((p : ℝ) • a)) (f : ZMod p → ℂ)
    (hc : ∀ (h : Fin s → ZMod p) (x : ZMod p),
      (∀ w : Vertex s, ∀ i : Fin r, |centered (((Gowers.vertex h x w).val:ℝ) • a) i| < 1/4) →
      Gowers.cube (fun _ : Vertex s => f) h x = 1) :
    (1/4:ℝ)^r ≤ Gowers.U s f := by
  choose k hk using ha
  let α : ZMod p →+ Grid p r :=
    AddMonoidHom.mk' (fun x i => (k i : ZMod p) * x)
      (fun x y => funext fun i => mul_add _ x y)
  refine Positive.lower hs α f (fun h x hh => hc h x (fun w i => ?_))
  exact Sharp.Obstruction.Window.centered_small hp (Gowers.vertex h x w)
    (a := a i) (k := k i) (hk i) (hh w i)

#print axioms Positive.contract
#print axioms window_lower_map
#print axioms window_lower
end Cyclic.Orders.Nil.Lower
end
