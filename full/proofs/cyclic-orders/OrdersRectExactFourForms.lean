import OrdersRectExactFourDefs

/-! Separately affine operations used before and after the common
slope test. The retraction onto old coordinates is linear. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open scoped Classical
set_option autoImplicit false
variable {p r s r' s' : ℕ} {I : Type}

def minus (Q R : BiAffine r s) : BiAffine r s :=
  ⟨Q.const-R.const,Q.left-R.left,Q.right-R.right,Q.bil-R.bil⟩

lemma eval_minus (Q R : BiAffine r s) (x : Vec r) (y : Vec s) :
    (minus Q R).eval x y = Q.eval x y - R.eval x y := by
  simp only [BiAffine.eval,minus,LinearMap.sub_apply]
  abel

def pull (Q : BiAffine r s) (a : Vec r' →ₗ[ℝ] Vec r) (b : Vec s' →ₗ[ℝ] Vec s) :
    BiAffine r' s' where
  const := Q.const
  left := Q.left.comp a
  right := Q.right.comp b
  bil :=
    { toFun := fun x => (Q.bil (a x)).comp b
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro c x; ext z; simp }

lemma eval_pull (Q : BiAffine r s) (a : Vec r' →ₗ[ℝ] Vec r) (b : Vec s' →ₗ[ℝ] Vec s)
    (x : Vec r') (y : Vec s') : (pull Q a b).eval x y = Q.eval (a x) (b y) := rfl

def fst (r d : ℕ) : Vec (r+d) →ₗ[ℝ] Vec r :=
  LinearMap.pi fun i => LinearMap.proj (i.castAdd d)

def snd (r d : ℕ) : Vec (r+d) →ₗ[ℝ] Vec d :=
  LinearMap.pi fun i => LinearMap.proj (Fin.natAdd r i)

lemma fst_append (x : Vec r) (y : Vec s) : fst r s (Fin.append x y) = x :=
  funext fun i => Fin.append_left x y i

lemma snd_append (x : Vec r) (y : Vec s) : snd r s (Fin.append x y) = y :=
  funext fun i => Fin.append_right x y i

lemma extends_fst {Z : ZMod p → Vec r} {Y : ZMod p → Vec (r+s)}
    (h : ∀ x i, Y x (i.castAdd s) = Z x i) : Refines Z Y := by
  refine ⟨⟨fst r s,fun x => funext (h x)⟩,fun a b => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Pi.sub_apply,← h a,← h b]
  exact norm_le_pi_norm (Y a - Y b) (i.castAdd s)

def extend (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (a : ZMod p) :=
  Fin.append (Z a) (Y a)

lemma refines_append (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) :
    Refines Z (extend Z Y) := extends_fst fun x i => Fin.append_left (Z x) (Y x) i

lemma freiman_eval {A : ZMod p → Prop} {Z : ZMod p → Vec r}
    (hf : Freiman A Z) (Q : BiAffine r s) (y : Vec s) :
    Freiman A (fun a => Q.eval (Z a) y) := by
  intro a b c d ha hb hc hd he
  have hh := hf _ _ _ _ ha hb hc hd he
  have h₁ := congrArg Q.left hh
  have h₂ := congrArg (fun x => Q.bil x y) hh
  simp only [map_add,LinearMap.add_apply] at h₁ h₂
  simp only [BiAffine.eval]
  linarith only [h₁,h₂]

def axisReadout (M : Vec r →ₗ[ℝ] (I → Vec s →ₗ[ℝ] ℝ)) (c : I → Vec s →ₗ[ℝ] ℝ)
    (i : I) : BiAffine r s :=
  ⟨0,0,c i,(LinearMap.proj i).comp M⟩

lemma axisReadout_eval (M : Vec r →ₗ[ℝ] (I → Vec s →ₗ[ℝ] ℝ)) (c : I → Vec s →ₗ[ℝ] ℝ)
    (i : I) (x : Vec r) (y : Vec s) :
    (axisReadout M c i).eval x y = (c + M x) i y := by
  simp [axisReadout,BiAffine.eval]

#print axioms freiman_eval
end Cyclic.Orders.NearFour.Exact.Axis
end
