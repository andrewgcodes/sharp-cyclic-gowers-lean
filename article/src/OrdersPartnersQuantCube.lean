import OrdersPartnersQuantProduct
import OrdersPartnersCard
import OrdersNetworkCube

noncomputable section
namespace Cyclic.Orders.Nil.Sampling
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


variable {d q k : ℕ}

lemma terms_card (q k : ℕ) : Fintype.card (Terms q k) ≤ (q+1)^k := by
  let u (t : Terms q k) (i : Fin q) : ℕ := if i ∈ t.val then 1 else 0
  have hu (t : Terms q k) : ∑ i, u t i ≤ k := by
    simpa [u,← sum_filter] using t.property
  choose code hc using fun t => Bin.Encoding.encode (u t) (hu t)
  have hi : Function.Injective code := by
    intro a b hab
    have he : u a = u b := by rw [← hc a,← hc b,hab]
    apply Subtype.ext
    ext i
    have h := congrFun he i
    by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val <;> simp [u,ha,hb] at h ⊢
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using
    Fintype.card_le_of_injective code hi

lemma coeff_bound {R : ℝ} (hR : 0 ≤ R) (f : Vertex q → ℝ) (h : ∀ t, ‖f t‖ ≤ R)
    (s : Vertex q) (hs : s.card ≤ k) :
    ‖coeff s f‖ ≤ ((2:ℝ)^(q+1))^k * R := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    rw [coeff_eq]
    have hz : ∀ t : proper (∅ : Vertex q), False := fun t => by simpa [proper] using t.property
    rw [sum_eq_zero (fun t _ => (hz t).elim), sub_zero,pow_zero,one_mul]
    exact h ∅
  | succ k ih =>
    let L := ((2:ℝ)^(q+1))^k * R
    have hp : R ≤ L := le_mul_of_one_le_left hR (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    have hc : (Fintype.card (proper s) : ℝ) ≤ 2^q := by
      have ht : Fintype.card (proper s) ≤ 2^q :=
        (Fintype.card_subtype_le _).trans_eq (by simp)
      exact_mod_cast ht
    have ha : ‖∑ t : proper s, coeff t.val f‖ ≤ (2:ℝ)^q * L := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : proper s, L := sum_le_sum fun t _ =>
          ih t.val (by have := card_lt_card (proper_lt t.property); omega)
        _ = (Fintype.card (proper s) : ℝ) * L := by rw [sum_const,card_univ,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (hR.trans hp)
    rw [coeff_eq,pow_succ' _ k,mul_assoc]
    refine (norm_sub_le _ _).trans ((add_le_add ((h s).trans hp) ha).trans ?_)
    change L + 2^q * L ≤ 2^(q+1) * L
    rw [pow_succ,mul_comm _ 2, two_mul,add_mul]
    exact add_le_add_left (le_mul_of_one_le_left (hR.trans hp) (one_le_pow₀ (by norm_num))) _

variable (G : Model d) (q : ℕ)

lemma dim_poly : dim G q ≤ d * (q+1)^G.step := by
  unfold dim Index
  rw [Fintype.card_sigma]
  have h (i : Fin d) : Fintype.card (Terms q (G.w i)) ≤ (q+1)^G.step :=
    (terms_card q _).trans (Nat.pow_le_pow_right (by omega) (G.degree i))
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by simp)

lemma decode_bound (x : Vec (dim G q)) (t : Vertex q) :
    ‖decode G q x t‖ ≤ (2:ℝ)^q * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have ht : Fintype.card (Terms q (G.w i)) ≤ 2^q :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Vertex])
  unfold decode
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Terms q (G.w i), ‖x‖ := by
      apply sum_le_sum
      intro s _
      by_cases hs : s.val ⊆ t
      · rw [mono,if_pos hs,mul_one]
        exact norm_le_pi_norm _ _
      · rw [mono,if_neg hs,mul_zero,norm_zero]
        exact norm_nonneg _
    _ = (Fintype.card (Terms q (G.w i)) : ℝ) * ‖x‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (norm_nonneg _)

lemma decode_sub (x y : Vec (dim G q)) (t : Vertex q) :
    decode G q (x-y) t = decode G q x t - decode G q y t := by
  rw [eq_sub_iff_add_eq,← decode_add,sub_add_cancel]

lemma decode_dist (x y : Vec (dim G q)) (t : Vertex q) :
    G.dist (decode G q x t) (decode G q y t) ≤ (2:ℝ)^q * (cubeModel G q).dist x y :=
  (ev G q t).dist_bound (by positivity) (fun b => decode_bound G q b t) x y

lemma reverse_bound {R : ℝ} (hr : 0 ≤ R) (x : Vec (dim G q))
    (h : ∀ t, ‖decode G q x t‖ ≤ R) :
    ‖x‖ ≤ ((2:ℝ)^(q+1))^G.step * R := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  apply all_keys
  intro i s
  rw [← decode_coeff G q x i s]
  exact coeff_bound hr (fun t => decode G q x t i)
    (fun t => (norm_le_pi_norm _ i).trans (h t)) _ (s.property.trans (G.degree i))

#print axioms dim_poly
#print axioms decode_dist
#print axioms reverse_bound

end Cyclic.Orders.Nil.Sampling
end
