import DenomScalarReflect

/-! Place a selected corner at the base by three signed cyclic rotations.
This permutation does not require the vertices to be distinct. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}

variable {H : Type} [AddCommGroup H] [Fintype H] {K : ℝ}

def step (b : Bool) (u : Box H) : Box H :=
  (u.1+addAt b u.2.1, u.2.2.1, u.2.2.2, if b then -u.2.1 else u.2.1)

def twist (b : Bool) (v : V) := if b then -v else v

omit [Fintype H] in
theorem step_inj (b : Bool) : Function.Injective (step b : Box H → Box H) := by
  rintro ⟨x,a,r,s⟩ ⟨y,a',r',s'⟩
  cases b <;> simp [step,addAt]
  · rintro rfl rfl rfl rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro he rfl rfl rfl
    exact ⟨add_right_cancel he,rfl,rfl,rfl⟩

omit [Fintype H] in
theorem delta_rotate (f : H → V) (x a b c : H) :
    delta f (x,b,c,a) = delta f (x,a,b,c) := by
  simp only [delta_planes,plane]
  rw [show x+c+a=x+a+c by abel,show x+b+a=x+a+b by abel,
    show x+b+c+a=x+a+b+c by abel]
  abel

omit [Fintype H] in
theorem step_delta (f : H → V) (b : Bool) (u : Box H) :
    delta f (step b u) = twist b (delta f u) := by
  obtain ⟨x,a,r,s⟩ := u
  cases b
  · simpa only [step,twist,addAt,Bool.false_eq_true,if_false,add_zero] using delta_rotate f x a r s
  · simp only [step,twist,addAt,if_true]
    rw [delta_rotate f (x+a) (-a) r s,delta_planes,delta_planes,add_neg_cancel_right,neg_sub]

def turn (i : Idx) (u : Box H) := step i.2.2 (step i.2.1 (step i.1 u))

def carry (i : Idx) (v : V) := twist i.2.2 (twist i.2.1 (twist i.1 v))

omit [Fintype H] in
theorem turn_inj (i : Idx) : Function.Injective (turn i : Box H → Box H) :=
  (step_inj _).comp ((step_inj _).comp (step_inj _))

omit [Fintype H] in
theorem turn_base (i : Idx) (u : Box H) : (turn i u).1 = vertex i u := by
  simp only [turn,step,vertex,Cube.shift,add_assoc]

omit [Fintype H] in
theorem turn_delta (i : Idx) (f : H → V) (u : Box H) :
    delta f (turn i u) = carry i (delta f u) := by
  simp only [turn,step_delta,carry]

theorem rare_at (f : H → V) (v : V) (hk : 2 ≤ K) (i : Idx) :
    pr (fun u => delta f u = v ∧ ¬ rich f (carry i v) K (vertex i u)) ≤ 1/K^16 := by
  apply le_trans _ (rare f (carry i v) hk)
  rw [pr_num,pr_num]
  apply div_le_div_of_nonneg_right _ (size_nonneg _)
  apply num_inj (turn i)
  · intro u hu
    rw [turn_base,turn_delta,hu.1]
    exact ⟨rfl,hu.2⟩
  · exact fun _ _ _ _ h => turn_inj _ h

#print axioms rare_at
end Cyclic.Denom.Scalar
end
