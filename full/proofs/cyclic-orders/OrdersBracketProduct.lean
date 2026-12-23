import OrdersBracketShape
import OrdersUnitsProduct

/-! In the product of ordered blocks, Lie coordinates are strict
matrices. The row gaps implement the grading exactly. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Blocks
open Tensor
variable {k : ℕ}

def dilate (H : Model e) (m : ℚ) : VecQ e →ₗ[ℚ] VecQ e where
  toFun x := fun i => m ^ H.w i * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [mul_left_comm]

def Dilates (H : Model e) := ∀ (m : ℚ) (x y : VecQ e),
  dilate H m (H.bracketQ x y) = H.bracketQ (dilate H m x) (dilate H m y)

def Pure (H : Model e) (n : ℕ) (x : VecQ e) :=
  ∀ i, x i ≠ 0 → H.w i = n

theorem Pure.dilated {n : ℕ} {x : VecQ e} (h : Pure H n x) (m : ℚ) :
    dilate H m x = m^n • x := by
  funext i
  change m^H.w i * x i = m^n * x i
  by_cases hx : x i = 0
  · simp [hx]
  rw [h _ hx]

theorem Pure.layer {n : ℕ} {x : VecQ e} (h : Pure H n x) : x ∈ H.layerQ n := by
  intro i hi
  by_contra hx
  exact hi.ne (h i hx)

theorem Dilates.pure {i j : ℕ} {x y : VecQ e} (h : Dilates H) (hx : Pure H i x)
    (hy : Pure H j y) : Pure H (i+j) (H.bracketQ x y) := by
  have he := h 2 x y
  rw [hx.dilated,hy.dilated,map_smul,map_smul,LinearMap.smul_apply,smul_smul,← _root_.pow_add,Nat.add_comm j i] at he
  intro a ha
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
    (mul_right_cancel₀ ha (congrFun he a))

abbrev block (f : Shape k) : Model (Tri.dim (f.row)) :=
  Tri.model (f.row) k (fun i => wt_le f.prof i.val)

theorem strict_dilate (f : Shape k) (m : ℚ) (x : VecQ (Tri.dim (f.row)))
    (a b : Row f.len) :
    Tri.strictQ (f.row) (dilate (block f) m x) a b =
      m^(f.row b - f.row a) * Tri.strictQ (f.row) x a b := by
  by_cases hab : f.row a < f.row b
  · rw [Tri.strictQ_key _ _ hab,Tri.strictQ_key _ _ hab]
    change m^(Tri.weight (f.row) _) * _ = _
    rw [Tri.weight_key]
  rw [Tri.strictQ_off _ _ hab,Tri.strictQ_off _ _ hab]; simp

theorem block_dilates (f : Shape k) : Dilates (block f) := by
  intro m x y
  let T := Tri.strictQ (f.row)
  have hm (a b : Row f.len) (x y : VecQ (Tri.dim (f.row))) :
      m^(f.row b-f.row a)*(T x * T y) a b =
      (T (dilate (block f) m x) * T (dilate (block f) m y)) a b := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl (fun c _ => ?_)
    unfold T
    rw [strict_dilate,strict_dilate]
    by_cases h₁ : f.row a < f.row c
    · by_cases h₂ : f.row c < f.row b
      · rw [show f.row b - f.row a =
            (f.row c - f.row a) + (f.row b - f.row c) by omega,_root_.pow_add]
        ring
      rw [Tri.strictQ_off _ _ h₂]; ring
    rw [Tri.strictQ_off _ _ h₁]; ring
  have hq := Tri.strictQ_bracket (f.row) k (fun i => wt_le f.prof i.val)
  apply Tri.strictQ_inj
  ext a b
  rw [strict_dilate,hq,hq,Matrix.sub_apply,Matrix.sub_apply,mul_sub,hm,hm]

def packMat (f : Shape k) (A : Mat f.len) : VecQ (Tri.dim (f.row)) :=
  fun i => A (Tri.order (f.row) i).val.1 (Tri.order (f.row) i).val.2

lemma packMat_key (f : Shape k) (A : Mat f.len) {a b : Row f.len} (h : f.row a < f.row b) :
    packMat f A (Tri.key (f.row) a b h) = A a b := by simp [packMat,Tri.key]

theorem packMat_edge (G : Model d) (u : Factors d) (f : Shape k) (x : Fin d) :
    Tri.strictQ (f.row) (packMat f (edge G f.len u f.prof x)) = edge G f.len u f.prof x := by
  ext a b
  by_cases h : f.row a < f.row b
  · rw [Tri.strictQ_key _ _ h,packMat_key]
  rw [Tri.strictQ_off _ _ h]
  symm
  by_contra hx
  have he : f.row a + G.w x = f.row b := edge_support G f.len u f.prof x a b hx
  have := G.positive x
  omega

theorem edge_pure (G : Model d) (u : Factors d) (f : Shape k) (x : Fin d) :
    Pure (block f) (G.w x) (packMat f (edge G f.len u f.prof x)) := by
  refine Tri.keys _ ?_
  intro a b h hx
  rw [packMat_key] at hx
  have he : f.row a + G.w x = f.row b := edge_support G f.len u f.prof x a b hx
  change Tri.weight (f.row) _ = _
  rw [Tri.weight_key]; omega

section
variable {ι : Type} [Fintype ι] (f : ι → Shape k)
open Interleaved

abbrev family (f : ι → Shape k) (i : ι) := block (f i)
abbrev ambient (f : ι → Shape k) := Interleaved.model (family f)
abbrev D (f : ι → Shape k) := Interleaved.dim (fun i => Tri.dim ((f i).row))

theorem family_bracket (i : ι) (x y : VecQ (D f)) :
    readQ (family f) i ((ambient f).bracketQ x y) =
      (block (f i)).bracketQ (readQ (family f) i x) (readQ (family f) i y) := by
  have h := (projection (family f) i).logQ_bracket (continuous_projection _ _) x y
  rw [projection_logQ] at h
  exact h

theorem ambient_dilates : Dilates (ambient f) := by
  intro m x y
  apply ext_readQ (family f)
  intro i
  change readQ (family f) i (fun j => m^(ambient f).w j * (ambient f).bracketQ x y j) =
    readQ (family f) i ((ambient f).bracketQ (fun j => m^(ambient f).w j * x j)
      (fun j => m^(ambient f).w j * y j))
  rw [family_bracket,readQ_weight,readQ_weight,readQ_weight,family_bracket]
  exact block_dilates (f i) _ _ _

def matrices : VecQ (D f) →ₗ[ℚ] ∀ i, Mat (f i).len :=
  LinearMap.pi fun i => (Tri.strictQ ((f i).row)).comp (readQ (family f) i)

theorem matrices_bracket (x y : VecQ (D f)) :
    matrices f ((ambient f).bracketQ x y) =
      matrices f x * matrices f y - matrices f y * matrices f x := by
  funext i
  change Tri.strictQ _ (readQ (family f) i ((ambient f).bracketQ x y)) = _
  rw [family_bracket]
  exact Tri.strictQ_bracket (f i).row k (fun j => wt_le (f i).prof j.val) _ _

def lift (G : Model d) (u : ι → Factors d) (x : Fin d) : VecQ (D f) :=
  packQ (family f) fun i => packMat (f i) (edge G (f i).len (u i) (f i).prof x)

theorem matrices_lift (G : Model d) (u : ι → Factors d) (x : Fin d) :
    matrices f (lift f G u x) = fun i => edge G (f i).len (u i) (f i).prof x := by
  funext i
  change Tri.strictQ _ (readQ (family f) i (lift f G u x)) = _
  rw [lift,readQ_packQ,packMat_edge]

theorem lift_pure (G : Model d) (u : ι → Factors d) (x : Fin d) :
    Pure (ambient f) (G.w x) (lift f G u x) := by
  refine all_keys (family f) ?_
  intro i j hj
  change readQ (family f) i (lift f G u x) j ≠ 0 at hj
  rw [lift,readQ_packQ] at hj
  change Interleaved.weight (family f) _ = _
  rw [weight_key]
  exact edge_pure _ _ _ _ j hj

end
#print axioms block_dilates
#print axioms ambient_dilates
#print axioms matrices_bracket
#print axioms matrices_lift
#print axioms lift_pure
end Blocks
end Cyclic.Orders.Nil.Model
end
