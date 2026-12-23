import GowersDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic

/-! Splitting a cube along a face, the derivative recursion, and autocorrelations. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {α β : Type} [Fintype α] [Fintype β]

theorem expect_prod (f : α × β → ℂ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ, expect_product]

theorem conj_expect (f : α → ℂ) : conj (𝔼 a, f a) = 𝔼 a, conj (f a) := by
  simp [Fintype.expect_eq_sum_div_card]

theorem expect_translate (x : H) (f : H → ℂ) :
    (𝔼 h, f (x + h)) = 𝔼 y, f y :=
  Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

theorem expect_pair (f g : H → ℂ) :
    (𝔼 h, 𝔼 x, f x * conj (g (x+h))) = (𝔼 x, f x) * conj (𝔼 y, g y) := by
  rw [expect_comm, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect, ← conj_expect, expect_translate]

theorem expect_sq (f : H → ℂ) :
    (𝔼 h, 𝔼 x, f x * conj (f (x+h))) = (↑(‖𝔼 x, f x‖ ^ 2) : ℂ) := by
  rw [expect_pair, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem complex_CS (f g : α → ℂ) :
    ‖𝔼 i, f i * conj (g i)‖ ^ 2 ≤ (𝔼 i, ‖f i‖ ^ 2) * 𝔼 i, ‖g i‖ ^ 2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2)
  simp_rw [norm_mul, Complex.norm_conj]
  exact expect_mul_sq_le_sq_mul_sq _ _ _

@[simp] theorem twist_zero (n : ℕ) : twist n 0 = 0 := by simp [twist]

@[simp] theorem twist_one (n : ℕ) : twist n 1 = 1 := by simp [twist]

@[simp] theorem norm_twist (n : ℕ) (z : ℂ) : ‖twist n z‖ = ‖z‖ := by
  unfold twist
  split <;> simp

@[simp] theorem twist_real (n : ℕ) (x : ℝ) : twist n x = x := by simp [twist]

theorem twist_succ (n : ℕ) (z : ℂ) : twist (n+1) z = conj (twist n z) := by
  unfold twist
  split_ifs <;> first | omega | simp

theorem twist_mul (n : ℕ) (z w : ℂ) :
    twist n (z*w) = twist n z * twist n w := by
  unfold twist
  split <;> simp

theorem twist_add (n : ℕ) (z w : ℂ) :
    twist n (z+w) = twist n z + twist n w := by
  unfold twist
  split <;> simp

theorem twist_conj (n : ℕ) (z : ℂ) : twist n (conj z) = conj (twist n z) := by
  unfold twist
  split <;> rfl

theorem U_nonneg (d : ℕ) (f : H → ℂ) : 0 ≤ U d f :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem U_pow_norm (d : ℕ) (f : H → ℂ) :
    U d f ^ (2^d) = ‖mixed (fun _ : Finset (Fin d) => f)‖ := by
  unfold U
  simpa using Real.rpow_inv_natCast_pow
    (norm_nonneg (mixed (fun _ : Finset (Fin d) => f))) (show (2:ℕ)^d ≠ 0 by positivity)

section
omit [Fintype H]

@[simp] theorem vertex_empty (h : Fin d → H) (x : H) : vertex h x ∅ = x := by
  simp [vertex]

@[simp] theorem vertex_singleton (h : Fin d → H) (x : H) (i : Fin d) :
    vertex h x {i} = x + h i := by simp [vertex]

theorem vertex_insert (h : Fin d → H) (x : H) {w : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ w) : vertex h x (insert i w) = vertex h (x + h i) w := by
  simp [vertex, sum_insert hi, add_assoc]

theorem succ_powerset (d : ℕ) :
    (univ.map (Fin.succEmb d)).powerset =
      univ.map (mapEmbedding (Fin.succEmb d)).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨w, _, rfl⟩ := mem_map.mp hs
    exact mem_powerset.mpr (map_subset_map.mpr (subset_univ _))
  · simp

@[simp] theorem zero_notMem_succ (w : Finset (Fin d)) : 0 ∉ w.map (Fin.succEmb d) := by
  simp

theorem prod_vertices_succ {M : Type} [CommMonoid M] (F : Finset (Fin (d+1)) → M) :
    (∏ w, F w) = (∏ w : Finset (Fin d), F (w.map (Fin.succEmb d))) *
      ∏ w : Finset (Fin d), F (insert 0 (w.map (Fin.succEmb d))) := by
  have he : (univ : Finset (Fin (d+1))) = insert 0 (univ.map (Fin.succEmb d)) := by
    rw [Fin.univ_succ, cons_eq_insert]
    rfl
  rw [← powerset_univ, he, prod_powerset_insert (zero_notMem_succ _), succ_powerset,
    prod_map, prod_map]
  rfl

theorem vertex_cons (h : Fin d → H) (t x : H) (w : Finset (Fin d)) :
    vertex (Fin.cons t h) x (w.map (Fin.succEmb d)) = vertex h x w := by
  simp [vertex, sum_map]

theorem vertex_cons_insert (h : Fin d → H) (t x : H) (w : Finset (Fin d)) :
    vertex (Fin.cons t h) x (insert 0 (w.map (Fin.succEmb d))) = vertex h (x+t) w := by
  rw [vertex_insert _ _ (zero_notMem_succ _), Fin.cons_zero, vertex_cons]

theorem cube_cons (f : H → ℂ) (h : Fin d → H) (t x : H) :
    cube (fun _ => f) (Fin.cons t h) x =
      cube (fun _ => f) h x * conj (cube (fun _ => f) h (x+t)) := by
  unfold cube
  rw [prod_vertices_succ]
  simp only [vertex_cons, vertex_cons_insert, card_insert_of_notMem (zero_notMem_succ _),
    card_map, twist_succ, map_prod]

theorem cube_delta (f : H → ℂ) (h : Fin d → H) (t x : H) :
    cube (fun _ => delta t f) h x = cube (fun _ => f) (Fin.cons t h) x := by
  rw [cube_cons]
  have he (w : Finset (Fin d)) : vertex h x w + t = vertex h (x+t) w := by
    unfold vertex
    abel
  simp only [cube, delta, he, twist_mul, twist_conj, prod_mul_distrib, map_prod]

end

omit [AddCommGroup H] in
theorem expect_cons (F : (Fin (d+1) → H) → ℂ) :
    (𝔼 g, F g) = 𝔼 t, 𝔼 h, F (Fin.cons t h) := by
  let E := Fin.consEquiv (n := d) (fun _ => H)
  rw [← Fintype.expect_equiv E (fun p => F (E p)) F (fun _ => rfl), expect_prod]
  rfl

theorem mixed_sq (d : ℕ) (f : H → ℂ) :
    mixed (fun _ : Finset (Fin (d+1)) => f) =
      ↑(𝔼 h : Fin d → H, ‖𝔼 x, cube (fun _ => f) h x‖ ^ 2) := by
  unfold mixed
  rw [expect_cons, expect_comm, Complex.ofReal_expect]
  refine expect_congr rfl fun h _ => ?_
  simp only [cube_cons]
  exact expect_sq (cube (fun _ => f) h)

theorem U_sq (d : ℕ) (f : H → ℂ) :
    U (d+1) f ^ (2^(d+1)) = 𝔼 h : Fin d → H, ‖𝔼 x, cube (fun _ => f) h x‖ ^ 2 := by
  rw [U_pow_norm, mixed_sq, Complex.norm_real, Real.norm_of_nonneg]
  exact expect_nonneg fun _ _ => sq_nonneg _

theorem U_pow (hd : 0 < d) (f : H → ℂ) :
    (↑(U d f ^ (2^d)) : ℂ) = mixed (fun _ : Finset (Fin d) => f) := by
  cases d with
  | zero => exact absurd hd (lt_irrefl _)
  | succ d => rw [U_sq, mixed_sq]

theorem mixed_succ (d : ℕ) (f : H → ℂ) :
    mixed (fun _ : Finset (Fin (d+1)) => f) =
      𝔼 t, mixed (fun _ : Finset (Fin d) => delta t f) := by
  unfold mixed
  rw [expect_cons]
  simp only [cube_delta]

theorem U_succ (hd : 0 < d) (f : H → ℂ) :
    U (d+1) f ^ (2^(d+1)) = 𝔼 t, U d (delta t f) ^ (2^d) := by
  apply Complex.ofReal_inj.mp
  rw [U_pow (Nat.succ_pos _), mixed_succ, Complex.ofReal_expect]
  simp only [U_pow hd]

omit [Fintype H] in
theorem cube_zero (f : H → ℂ) (h : Fin 0 → H) (x : H) :
    cube (fun _ => f) h x = f x := by
  have hu : (univ : Finset (Finset (Fin 0))) = {∅} := by
    rw [← powerset_univ]
    simp
  rw [cube, hu, prod_singleton, vertex_empty, card_empty]
  rfl

theorem U_one (f : H → ℂ) : U 1 f = ‖𝔼 x, f x‖ := by
  apply (pow_left_inj₀ (U_nonneg _ _) (norm_nonneg _) (show (2:ℕ)^1 ≠ 0 by decide)).mp
  simpa [cube_zero, Fintype.expect_const] using U_sq 0 f

omit [Fintype H] in
theorem cube_real (f : H → ℝ) (h : Fin d → H) (x : H) :
    cube (fun _ y => ↑(f y)) h x = ↑(∏ w, f (vertex h x w)) := by
  simp [cube]

theorem S_cast (f : H → ℝ) (h : Fin d → H) :
    (↑(S f h) : ℂ) = 𝔼 x, cube (fun _ y => ↑(f y)) h x := by
  simp only [S, Complex.ofReal_expect, cube_real]

theorem S_sq (d : ℕ) (f : H → ℝ) :
    (𝔼 h : Fin d → H, S f h ^ 2) = U (d+1) (fun x => (f x : ℂ)) ^ (2^(d+1)) := by
  rw [U_sq]
  simp only [← S_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem S_cons (f : H → ℝ) (h : Fin d → H) (t : H) :
    S f (Fin.cons t h) = 𝔼 x, (∏ w, f (vertex h x w)) * ∏ w, f (vertex h (x+t) w) := by
  apply Complex.ofReal_inj.mp
  rw [S_cast, Complex.ofReal_expect]
  simp only [cube_cons]
  simp only [cube_real, Complex.conj_ofReal, Complex.ofReal_mul]

#print axioms U_pow
#print axioms U_one
#print axioms U_succ
#print axioms S_sq
#print axioms S_cons
end Cyclic.Gowers
