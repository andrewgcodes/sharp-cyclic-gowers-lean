import OrdersResponseDraw

/-! The two completions have the same middle point. The change
of variables leaves four independent entries per partner, so they
can all be frozen before taking the pair charts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {H : Type} [AddCommGroup H] [Fintype H] {n k : ℕ}

abbrev Free (H : Type) := (Point H × Point H) × (Point H × Point H)

def movement (z : Free H) := shift z.1.1 z.1.2 z.2.1 z.2.2

def join (D : Point H → Prop) (t t' : Point H) (a : Point (Point H)) :=
  Slice D t a.1 a.2.1 (t+a.1-a.2.1) ∧ Slice D t' a.1 a.2.2 (t'+a.1-a.2.2)

def encode (t t' : Point H) (a : Point (Point H)) : Free H :=
  ((a.2.1,t+a.1-a.2.1),(a.2.2,t'+a.1-a.2.2))

omit [Fintype H] in
theorem moved (t t' : Point H) (a : Point (Point H)) : t + movement (encode t t' a) = t' := by
  unfold movement shift encode
  dsimp only
  abel

omit [Fintype H] in
lemma complete_word {D : Point H → Prop} {t t' : Point H} {a : Point (Point H)}
    (h : join D t t' a) :
    let z := encode t t' a
    Paired D z.1.1 z.1.2 z.2.1 z.2.2 t := by
  intro z
  have e : t+shift z.1.1 z.1.2 z.2.1 z.2.2 = t' := moved _ _ _
  rw [Paired,e]
  simp only [z,encode,Full]
  rw [show a.2.1+(t+a.1-a.2.1)-t=a.1 by abel,show a.2.2+(t'+a.1-a.2.2)-t'=a.1 by abel]
  exact h

def price (n k : ℕ) :=
  eps (64*n+2) * small n k * (eps (64*n+1) * eps (64*n+1))

theorem join_mass {D : Point H → Prop} {t t' : Point H} (h : partners D n k t t') :
    price n k ≤ pr (join D t t') := by
  let R := eligible D (64*n+1)
  apply (mul_le_mul_of_nonneg_right h (mul_nonneg (eps_pos (64*n+1)).le (eps_pos (64*n+1)).le)).trans
  refine Cube.pr_partial (Counting.common R t t')
    (fun u (c : Point H × Point H) => join D t t' (u,c)) ?_
  rintro u ⟨hu,hv⟩
  let P := fun a c => Slice D a u c (a+u-c)
  change eps _ * eps _ ≤ pr (fun z : Point H × Point H => P t z.1 ∧ P t' z.2)
  rw [NearFour.Exact.Cubic.pr_prod]
  exact mul_le_mul hu hv (eps_pos _).le (Cube.pr_range _).1

def exchange (H : Type) [AddCommGroup H] (k : ℕ) :
    (Point H × (Fin k → Point H)) × (Fin k → Point (Point H)) ≃
    Point H × (Fin k → Free H) where
  toFun z := (z.1.1,fun i => encode z.1.1 (z.1.2 i) (z.2 i))
  invFun z := ((z.1,fun i => z.1+movement (z.2 i)),
    fun i => ((z.2 i).1.1+(z.2 i).1.2-z.1,(z.2 i).1.1,(z.2 i).2.1))
  left_inv z := by
    refine Prod.ext (Prod.ext rfl (funext fun i => moved _ _ _)) (funext fun i => ?_)
    refine Prod.ext ?_ rfl
    change (z.2 i).2.1+(z.1.1+(z.2 i).1-(z.2 i).2.1)-z.1.1 = (z.2 i).1
    abel
  right_inv z := by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only [encode,movement,shift]
    exact Prod.ext (Prod.ext rfl (by abel)) (Prod.ext rfl (by abel))

#print axioms join_mass
#print axioms exchange
end Cyclic.Orders.Joint.Response
end
