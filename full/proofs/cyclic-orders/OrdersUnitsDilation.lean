import OrdersUnitsBCH
import OrdersDenomFrameColumns

/-! One weighted dilation clears the lattice on every block. The
inverse dilation on each chosen lift preserves all filtration levels. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units
open Sharp.Vertical
set_option autoImplicit false

structure Cover {e d : ℕ} (U : Model e) (G : Model d) where
  S : Submodule ℚ (VecQ e)
  q : VecQ e →ₗ[ℚ] VecQ d
  bracket : ∀ x ∈ S, ∀ y ∈ S, U.bracketQ x y ∈ S ∧
    q (U.bracketQ x y) = G.bracketQ (q x) (q y)
  lift : ∀ i : Fin d, ∃ x ∈ realSpace S, U.level (G.w i) x ∧ extendQ q x = axis i 1
  lattice : ∀ x, integral x → integral (G.exp (extendQ q (U.log x)))

variable {e d : ℕ} {U : Model e} {G : Model d}

def dilation (U : Model e) (m : ℚ) : VecQ e →ₗ[ℚ] VecQ e where
  toFun x i := m^U.w i * x i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

lemma extend_dilation (U : Model e) (M : ℕ) (x : Vec e) (i : Fin e) :
    extendQ (dilation U M) x i = (M:ℝ)^U.w i * x i := by
  let f : Vec e →ₗ[ℝ] Vec e :=
    { toFun := fun y j => (M:ℝ)^U.w j * y j
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  have he : extendQ (dilation U M) = f := by
    apply of_rational_eq
    intro y
    rw [extendQ_apply]
    funext j
    change (((M:ℚ)^U.w j * y j : ℚ) : ℝ) = (M:ℝ)^U.w j * (y j:ℝ)
    push_cast
    rfl
  rw [he]
  rfl

lemma dilation_grid (q : VecQ e →ₗ[ℚ] VecQ d) (U : Model e) (G : Model d) :
    ∃ M : ℕ, 0 < M ∧ ∀ x, integral x →
      integral (G.exp (extendQ (q.comp (dilation U M)) (U.log x))) := by
  obtain ⟨a,ha,hlog⟩ := U.log_denom
  obtain ⟨b,hb,hq⟩ := G.exp_grid_map q
  let M := b*a
  refine ⟨M,Nat.mul_pos hb ha,fun x hx => ?_⟩
  let v := fun i : Fin e => (M:ℝ)^(U.w i-1) * ((a:ℝ) • U.log x) i
  have hv : integral v := fun i =>
    GridScale.mul ⟨(M:ℤ)^(U.w i-1),by simp⟩ (hlog x hx i)
  have he : extendQ (dilation U M) (U.log x) = (b:ℝ) • v := by
    funext i
    rw [extend_dilation,show (M:ℝ)^U.w i = (M:ℝ)^(U.w i-1) * M by
      rw [← pow_succ,Nat.sub_add_cancel (U.positive i)]]
    simp only [M,v,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
  rw [extendQ_compose,LinearMap.comp_apply,he,map_smul]
  exact hq _ dvd_rfl _ hv

theorem Presentation.scaled_cover (P : Presentation U G) :
    ∃ (M : ℕ) (Q : Cover U G), 0 < M ∧ Q.S = P.S ∧ Q.q = P.q.comp (dilation U M) := by
  obtain ⟨M,hM,h⟩ := dilation_grid P.q U G
  let m : ℚ := M
  have hm : m ≠ 0 := by unfold m; positivity
  refine ⟨M,⟨P.S,P.q.comp (dilation U m),?_,?_,h⟩,hM,rfl,rfl⟩
  · intro x hx y hy
    refine ⟨(P.bracket _ hx _ hy).1,?_⟩
    have he : dilation U m (U.bracketQ x y) = U.bracketQ (dilation U m x) (dilation U m y) :=
      P.scale _ _ _
    rw [LinearMap.comp_apply,he]
    exact (P.bracket _ (P.grade m x hx) _ (P.grade m y hy)).2
  intro i
  obtain ⟨x,hx,hf,hq⟩ := P.lift i
  let y := dilation U m⁻¹ x
  refine ⟨realQ y,realSpace_mem (P.grade m⁻¹ x hx),?_,?_⟩
  · intro j hj
    change (((m⁻¹)^U.w j * x j : ℚ) : ℝ) = 0
    rw [hf j hj,mul_zero,Rat.cast_zero]
  have he : dilation U m y = x := by
    funext j
    change m^U.w j * ((m⁻¹)^U.w j * x j) = x j
    rw [inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ hm)]
  rw [extendQ_apply,LinearMap.comp_apply,he,hq,realQ_unit]

theorem Presentation.cover (P : Presentation U G) : Nonempty (Cover U G) := by
  obtain ⟨_,Q,_⟩ := P.scaled_cover
  exact ⟨Q⟩

namespace Cover
variable (P : Cover U G)
def Inside (x : Vec e) := U.log x ∈ realSpace P.S
def map (x : Vec e) := G.exp (extendQ P.q (U.log x))

@[simp] theorem zero : P.Inside 0 := by
  rw [Inside,U.log_zero]
  exact Submodule.zero_mem _

@[simp] theorem map_zero : P.map 0 = 0 := by simp [map]

theorem mul {x y : Vec e} (hx : P.Inside x) (hy : P.Inside y) :
    P.Inside (U.mul x y) := by
  rw [Inside,U.log_mul]
  exact U.logMul_mem_rat (fun _ a _ b => (P.bracket _ a _ b).1) hx hy

theorem inv {x : Vec e} (hx : P.Inside x) : P.Inside (U.inv x) := by
  rw [Inside,U.log_inv]
  exact Submodule.neg_mem _ hx

theorem map_mul {x y : Vec e} (hx : P.Inside x) (hy : P.Inside y) :
    P.map (U.mul x y) = G.mul (P.map x) (P.map y) := by
  rw [map,U.log_mul,U.map_logMul_rat G P.q P.bracket hx hy,G.exp_logMul]
  rfl

theorem map_inv (x : Vec e) : P.map (U.inv x) = G.inv (P.map x) := by
  rw [map,U.log_inv,map_neg,G.exp_neg]
  rfl

theorem map_equiv {x y : Vec e} (hx : P.Inside x) (hy : P.Inside y) (he : U.EquivMod x y) :
    G.EquivMod (P.map x) (P.map y) := by
  have hh : integral (P.map (U.mul (U.inv x) y)) := P.lattice _ he
  rw [P.map_mul (P.inv hx) hy,P.map_inv] at hh
  exact hh

#print axioms Presentation.cover
#print axioms map_equiv
end Cover
end Cyclic.Orders.Nil.Units
end
