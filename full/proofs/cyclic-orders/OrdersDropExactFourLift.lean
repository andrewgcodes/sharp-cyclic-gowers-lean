import OrdersDropExactFourProject

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Flat
open Module U3.Lifts
variable {p a n d k h r : ℕ} [NeZero p] {A : Finset (Plane p)} {P : Fin d → ZMod p}


def axis (Ω : Finset (Plane p)) : V Ω := Pi.single (.inl true) 1
def errorLift (Ω : Finset (Plane p)) (P : Fin d → ZMod p) (i : Fin d) : V Ω :=
  lift Ω 0 (0,P i) - lift Ω 0 0

def point (Ω : Finset (Plane p)) (o x : Plane p) : V Ω :=
  lift Ω o x - lift Ω o o

def residue (Ω : Finset (Plane p)) (P : Fin d → ZMod p)
    (o x y : Plane p) (z : Fin d → ℤ) : V Ω :=
  point Ω o x + point Ω o y - ev (errorLift Ω P) z

variable {Ω : Finset (Plane p)} {o x y c : Plane p} {z : Fin d → ℤ}

lemma valid_residue (Ω : Finset (Plane p)) (P : Fin d → ZMod p) (o x y : Plane p) (z : Fin d → ℤ) :
    residue Ω P o x y z ∈ valid Ω := by
  refine (valid Ω).sub_mem ((valid Ω).add_mem (lift_sub_valid _ _ _) (lift_sub_valid _ _ _))
    (Submodule.sum_mem _ ?_)
  exact fun i _ => (valid Ω).smul_mem _ (lift_sub_valid _ _ _)

lemma base_residue (h : c.1 = (x+y).1) (hv : (x+y).2-c.2 = ev P z) :
    base (residue Ω P o x y z) = c-(o+o) := by
  have h₀ : base (ev (errorLift Ω P) z) = (0,ev P z) := by
    ext <;> simp [base,ev,errorLift,lift,Finset.sum_apply]
  rw [residue,base_sub,h₀,point,point,show ∀ v w : V Ω, base (v+w) = base v + base w from
    fun v w => by ext <;> simp [base],base_sub,base_sub,base_lift,base_lift,base_lift,←hv]
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,h] <;> abel

def GoodSize (Ω : Finset (Plane p)) (w : V Ω) :=
  ∀ i, i ≠ .inl true → |(w i:ℝ)| ≤ p/4

lemma equal_mod (u v : V Ω) (hu : u ∈ valid Ω) (hv : v ∈ valid Ω)
    (hs : GoodSize Ω u) (ht : GoodSize Ω v) (he : base u = base v)
    (f : V Ω →ₗ[ℤ] (Fin r → ℤ)) (hf : f (axis Ω) = 0) : f u = f v := by
  have aux (i : Idx Ω) (hi : i ≠ .inl true) : u i = v i := by
    apply Extract.exact_mod (p:=p)
    · rcases i with (j|θ)
      · cases j
        · exact congrArg Prod.fst he
        · exact (hi rfl).elim
      · rw [hu θ,hv θ,he]
    have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    exact (abs_sub _ _).trans_lt (by linarith [hs i hi,ht i hi])
  have hz : u-v = (u (.inl true)-v (.inl true)) • axis Ω := by
    funext i
    by_cases hi : i = .inl true
    · subst i; simp [axis]
    · simp [axis,hi,aux i hi]
  rw [←sub_eq_zero,←map_sub,hz,map_smul,hf,smul_zero]

lemma good_residue (B : Band a k h n A P) (z : Fin d → ℤ)
    (hz : ∀ j, (z j).natAbs ≤ 2^(a*n))
    (hx : U3.Short.Inside ((p:ℝ)/32) (point B.Ω o x))
    (hy : U3.Short.Inside ((p:ℝ)/32) (point B.Ω o y)) :
    GoodSize B.Ω (residue B.Ω P o x y z) := by
  intro i hi
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu (j) : |(errorLift B.Ω P j i:ℝ)| ≤ p/(16*(d+1:ℝ)*2^(a*n)) := by
    rcases i with (b|θ)
    · cases b
      · simp [errorLift,lift]
        positivity
      · exact (hi rfl).elim
    · simpa [errorLift,lift,dot] using B.vert θ.val θ.property j
  have ha : |(ev (errorLift B.Ω P) z i:ℝ)| ≤ p/16 := by
    simp only [ev,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, (2:ℝ)^(a*n) * (p/(16*(d+1:ℝ)*2^(a*n))) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,←U3.Short.natAbs_real]
        exact mul_le_mul (by exact_mod_cast hz j) (hu j) (abs_nonneg _) (by positivity)
      _ ≤ p/16 := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        linarith
  simp only [residue,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
  refine (abs_sub _ _).trans ?_
  linarith only [ha,hx i,hy i,abs_add_le ((point B.Ω o x i):ℝ) (point B.Ω o y i:ℝ),hp]

end Flat
end Cyclic.Orders.NearFour.Exact
end
