import OrdersDescentNearFourLine
import Mathlib.LinearAlgebra.Lagrange

/-! Tensor interpolation on four nodes in each coordinate. A single
separately cubic map will be used at every scale. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
open Finset Nil.Period
open scoped BigOperators
set_option autoImplicit false
variable {s d : ℕ} {R ε : ℝ}

def growth (R : ℝ) := 32 * (R+4)^3

lemma growth_one (hR : 0 ≤ R) : 1 ≤ growth R := by
  have h := one_le_pow₀ (show (1:ℝ) ≤ R+4 by linarith) (n:=3)
  unfold growth
  linarith

lemma bin_bound {x : ℝ} (hx : |x| ≤ R) (m : ℕ) (hm : m ≤ 3) :
    |bin m x| ≤ (R+4)^m := by
  have hR := (abs_nonneg x).trans hx
  induction m with
  | zero => simp
  | succ m ih =>
    have hn : (m:ℝ) ≤ 4 := by exact_mod_cast (show m ≤ 4 by omega)
    rw [bin_succ,abs_div,abs_mul,pow_succ]
    apply le_trans (div_le_self (by positivity) (by rw [abs_of_nonneg (by positivity)]; linarith))
    apply mul_le_mul (ih (by omega)) _ (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (add_le_add hx (by simpa using hn))

lemma scalar_bound {f : ℝ → ℝ} (hf : uni.deg 3 f) (hε : 0 ≤ ε)
    (hb : ∀ n : Fin 4, |f n.val| ≤ ε) {x : ℝ} (hx : |x| ≤ R) : |f x| ≤ growth R * ε := by
  have hR := (abs_nonneg x).trans hx
  rw [← congrFun (newton hf) x,curve]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ha (i : Fin (3+1)) :
      |coeff f i.val * bin i.val x| ≤ (2:ℝ)^3 * ε * (R+4)^3 := by
    rw [abs_mul]
    have h : i.val ≤ 3 := by omega
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · exact (coeff_bound i.val (fun n hn => hb ⟨n,by omega⟩)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hε)
    exact (bin_bound hx _ h).trans (pow_le_pow_right₀ (by linarith) h)
  refine (sum_le_sum (s:=univ) fun i _ => ha i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,growth]
  norm_num
  ring

abbrev Nodes (s : ℕ) := Fin s → Fin 4
def nodes (u : Nodes s) : Vec s := fun i => (u i).val

def Cubic (P : Vec s → Vec d) : Prop :=
  ∀ (i : Fin s) (x : Vec s) (j : Fin d), uni.deg 3 (fun t => P (Function.update x i t) j)

lemma Cubic.scale {P : Vec s → Vec d} (hp : Cubic P) (r : ℝ) :
    Cubic (fun x => P (r • x)) := by
  intro i x j
  obtain ⟨q,hq,he⟩ := hp i (r • x) j
  have hs (t : ℝ) : r • Function.update x i t = Function.update (r • x) i (r*t) := by
    ext l
    by_cases h : l = i <;> simp [h]
  simp only [hs,he]
  exact uni.eval (uni.scale r uni_id) q hq

def lag (i : Fin 4) := Lagrange.basis univ (fun j : Fin 4 => (j.val:ℝ)) i

lemma nodes_inj : Set.InjOn (fun j : Fin 4 => (j.val:ℝ)) (univ : Finset (Fin 4)) := by
  intro i _ j _ h
  exact Fin.ext (Nat.cast_injective (R:=ℝ) h)

lemma lag_deg (i : Fin 4) : uni.deg 3 (fun t => (lag i).eval t) :=
  ⟨lag i,by rw [lag,Lagrange.natDegree_basis nodes_inj (mem_univ _)]; simp,fun _ => rfl⟩

def tensor (v : Nodes s → Vec d) (x : Vec s) : Vec d :=
  fun j => ∑ u : Nodes s, (∏ i, (lag (u i)).eval (x i)) * v u j

lemma tensor_nodes (v : Nodes s → Vec d) (u : Nodes s) : tensor v (nodes u) = v u := by
  ext j
  rw [tensor,sum_eq_single_of_mem u (mem_univ _)]
  · have h (i : Fin s) : (lag (u i)).eval (nodes u i) = 1 :=
      Lagrange.eval_basis_self nodes_inj (mem_univ _)
    simp [h]
  intro w _ h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hz : (lag (w i)).eval (nodes u i) = 0 :=
    Lagrange.eval_basis_of_ne (v:=fun j : Fin 4 => (j.val:ℝ)) hi (mem_univ _)
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) hz) _

lemma tensor_cubic (v : Nodes s → Vec d) : Cubic (tensor v) := by
  intro i x j
  apply uni.sum (f:=fun u t => (∏ l, (lag (u l)).eval (Function.update x i t l)) * v u j)
  intro u _
  let c := ∏ l ∈ univ.erase i, (lag (u l)).eval (x l)
  have he (t : ℝ) : (∏ l, (lag (u l)).eval (Function.update x i t l)) =
      (lag (u i)).eval t * c := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    refine prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (mem_erase.mp hl).1]
  simp only [he,mul_assoc]
  simpa only [mul_comm (c * v u j)] using uni.scale (c * v u j) (lag_deg (u i))


/-- Extend a pointwise statement over a rectangular grid one
coordinate at a time, keeping a bound for all intermediate points. -/
lemma extend_box {X : Type} (v : Fin 4 → X) (A : X → Prop) (hv : ∀ n, A (v n))
    (B : ℕ → (Fin s → X) → Prop) (h₀ : ∀ u : Nodes s, B 0 (v ∘ u))
    (step : ∀ j (x : Fin s → X) (i : Fin s), (∀ l, A (x l)) →
      (∀ n, B j (Function.update x i (v n))) → B (j+1) x)
    (x : Fin s → X) (hx : ∀ i, A (x i)) : B s x := by
  suffices ∀ S : Finset (Fin s), ∀ y : Fin s → X, (∀ i, A (y i)) →
      (∀ i ∉ S, ∃ n, y i = v n) → B S.card y by
    simpa using this univ x hx (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    choose u hu using fun i => hy i (notMem_empty _)
    rw [card_empty,show y = v ∘ u from funext hu]
    exact h₀ u
  | @insert i S hi ih =>
    intro y hy hv'
    rw [card_insert_of_notMem hi]
    apply step _ _ i hy
    intro n
    apply ih
    · intro l
      by_cases hl : l = i
      · simpa [hl] using hv n
      rw [Function.update_of_ne hl]
      exact hy l
    intro l hl
    by_cases he : l = i
    · exact ⟨n,by simp [he]⟩
    rw [Function.update_of_ne he]
    exact hv' l (by simp [he,hl])

lemma Cubic.bound {P : Vec s → Vec d} (hp : Cubic P) (hR : 3 ≤ R) (hε : 0 ≤ ε)
    (hb : ∀ u, ‖P (nodes u)‖ ≤ ε) (x : Vec s) (hx : ∀ i, |x i| ≤ R) :
    ‖P x‖ ≤ growth R ^ s * ε := by
  have hpos : 0 ≤ growth R := le_trans zero_le_one (growth_one (by linarith))
  refine extend_box (fun i => (i.val:ℝ)) (fun t => |t| ≤ R) ?_
    (fun n y => ‖P y‖ ≤ growth R ^ n * ε) ?_ ?_ x hx
  · intro n
    rw [Nat.abs_cast]
    exact (show (n.val:ℝ) ≤ 3 by exact_mod_cast (show n.val ≤ 3 by omega)).trans hR
  · simpa only [pow_zero,one_mul] using! hb
  intro n y i hy hi
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs, pow_succ',mul_assoc]
  have hb' (l : Fin 4) : |P (Function.update y i l.val) j| ≤ growth R ^ n * ε := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (hi l)
  simpa using scalar_bound (hp i y j) (by positivity) hb' (hy i)

#print axioms tensor_cubic
#print axioms Cubic.bound
end Cyclic.Orders.NearFour.Probe
end
