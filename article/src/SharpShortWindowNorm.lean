import SharpShortWindowFourier

/-! Windowing is contractive for the fourth Gowers norm. Its mean
keeps at least the mass at frequency zero even when the coordinate
homomorphisms have many dependencies. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Window
open Finset Coord
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p]
variable {H : Type} [AddCommGroup H] [Fintype H]

lemma char_mean (α : H →+ Grid p r) (k : Grid p r) :
    (𝔼 x : H, char k (α x)) = if ∀ x, char k (α x) = 1 then 1 else 0 := by
  split
  next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨u,hu⟩ := h
    have he : char k (α u) * (𝔼 x : H, char k (α x)) = 𝔼 x : H, char k (α x) := by
      rw [mul_expect]
      exact Fintype.expect_equiv (Equiv.addLeft u) _ _
        (fun x => by rw [Equiv.coe_addLeft,map_add,char_add])
    exact (mul_eq_zero.mp (show (char k (α u)-1) * (𝔼 x : H, char k (α x)) = 0 by
      rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hu)

theorem W_mean (α : H →+ Grid p r) : (1/4:ℝ)^r ≤ 𝔼 x, W (α x) := by
  let f := fun k : Grid p r => if ∀ x, char k (α x) = 1 then weight k else 0
  have he : (𝔼 x, W (α x)) = ∑ k, f k := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_expect,Complex.ofReal_sum]
    simp only [W_expansion,expect_sum_comm,← mul_expect,char_mean]
    apply sum_congr rfl
    intro k _
    unfold f
    split <;> simp
  rw [he]
  have hf (k : Grid p r) : 0 ≤ f k := by
    unfold f
    split
    · exact weight_nonneg _
    · exact le_rfl
  refine (weight_zero p r).trans ?_
  simpa only [f,char_zero_left,forall_const,if_true] using
    single_le_sum (f := f) (fun k _ => hf k) (mem_univ (0 : Grid p r))

theorem modulate (α : H →+ Grid p r) (k : Grid p r) (f : H → ℂ) :
    Gowers.U 4 (fun x => char k (α x) * f x) = Gowers.U 4 f := by
  have he (t : H) : Gowers.delta t (fun x => char k (α x) * f x) =
      fun x => conj (char k (α t)) * Gowers.delta t f x := by
    funext x
    simp only [Gowers.delta,map_add,char_add,map_mul]
    linear_combination conj (char k (α t)) * f x * conj (f (x+t)) * char_mul_conj k (α x)
  apply (pow_left_inj₀ (Gowers.U_nonneg _ _) (Gowers.U_nonneg _ _)
    (show (2:ℕ)^(3+1) ≠ 0 by decide)).mp
  change Gowers.U (3+1) _ ^ _ = Gowers.U (3+1) _ ^ _
  rw [Gowers.U_succ (by decide),Gowers.U_succ (by decide)]
  simp only [he,Gowers.U_const_mul,Complex.norm_conj,norm_char,one_mul]

theorem contract (α : H →+ Grid p r) (f : H → ℂ) :
    Gowers.U 4 (fun x => (W (α x) : ℂ) * f x) ≤ Gowers.U 4 f := by
  let g := fun k : Grid p r => fun x => (weight k : ℂ) * (char k (α x) * f x)
  have he (x) : (W (α x) : ℂ) * f x = ∑ k, g k x := by
    rw [W_expansion,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [he]
  refine (Gowers.U_sum 4 g).trans_eq ?_
  simp only [g,Gowers.U_const_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _),
    modulate,← sum_mul,weight_sum,one_mul]

omit [Fintype H] in
lemma weighted_cube (α : H →+ Grid p r) (f : H → ℂ) (h : Fin 4 → H) (x : H)
    (hc : (∀ v : Vertex 4, ∀ i, w (α (Gowers.vertex h x v) i) ≠ 0) →
      Gowers.cube (fun _ : Vertex 4 => f) h x = 1) :
    Gowers.cube (fun _ : Vertex 4 => fun y => (W (α y) : ℂ) * f y) h x =
      Gowers.cube (fun _ : Vertex 4 => fun y => (W (α y) : ℂ)) h x := by
  have he : Gowers.cube (fun _ : Vertex 4 => fun y => (W (α y) : ℂ) * f y) h x =
      Gowers.cube (fun _ : Vertex 4 => fun y => (W (α y) : ℂ)) h x *
        Gowers.cube (fun _ : Vertex 4 => f) h x := by
    simp only [Gowers.cube,Gowers.twist_mul,prod_mul_distrib]
  rw [he]
  by_cases hu : ∀ v : Vertex 4, ∀ i, w (α (Gowers.vertex h x v) i) ≠ 0
  · rw [hc hu,mul_one]
  push Not at hu
  obtain ⟨v,i,hv⟩ := hu
  have hz : W (α (Gowers.vertex h x v)) = 0 := prod_eq_zero (mem_univ i) hv
  have ht : Gowers.cube (fun _ : Vertex 4 => fun y => (W (α y) : ℂ)) h x = 0 :=
    prod_eq_zero (mem_univ v) (by simp only [hz,Complex.ofReal_zero,Gowers.twist_zero])
  rw [ht,zero_mul]

theorem lower (α : H →+ Grid p r) (f : H → ℂ)
    (hc : ∀ h : Fin 4 → H, ∀ x, (∀ v : Vertex 4, ∀ i, w (α (Gowers.vertex h x v) i) ≠ 0) →
      Gowers.cube (fun _ : Vertex 4 => f) h x = 1) :
    (1/4:ℝ)^r ≤ Gowers.U 4 f := by
  have hm := Gowers.U_mean_le 4 (fun x => (W (α x) : ℂ))
  rw [← Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs] at hm
  have he : Gowers.U 4 (fun x => (W (α x) : ℂ) * f x) = Gowers.U 4 (fun x => (W (α x) : ℂ)) := by
    unfold Gowers.U Gowers.mixed
    simp_rw [fun h x => weighted_cube α f h x (hc h x)]
  exact (W_mean α).trans ((le_abs_self _).trans (hm.trans (he.ge.trans (contract α f))))

#print axioms W_mean
#print axioms contract
#print axioms lower
end Cyclic.Sharp.Obstruction.Window
end
