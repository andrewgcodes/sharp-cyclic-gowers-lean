import OrdersCoordNearFourDefs

/-! Integer column witnesses. An arbitrary integral matrix in the
pattern preserves the base entry. Its pair entries need not yet be
products. Their discrepancy after applying the gate remains integral. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Coord.Resolution (IsZ)
open Finset
open scoped Matrix Classical
set_option autoImplicit false
variable {r s p : ℕ} (G : Gate r s)

def phase (a : Point r s) : ℝ := G.α a.1 a.2 - G.E a.1 a.2

lemma tail_input (v : Vec r) (t : ZMod p) : tail (input v t) = v := by
  ext; simp [tail,input]

lemma tail_add (a b : Vec (r+1)) : tail (a+b) = tail a + tail b := rfl

lemma tail_integral {x : Vec (r+1)} (h : Nil.integral x) : Nil.integral (tail x) :=
  fun i => h i.succ

lemma square_integral {x : Vec r} (h : Nil.integral x) (i j : Fin r) :
    IsZ (square x i j) := IsZ.mul (h i) (h j)

def Whole (c : Letter (r+1) s → ℝ) : Prop := c .base = 1 ∧ ∀ i, IsZ (c i)

lemma decompose {c : Letter (r+1) s → ℝ} (hc : Whole c) :
    ∃ (x : Vec (r+1)) (y : Vec s) (v : Fin (r+1) → Fin (r+1) → ℝ) (h : ℝ), Nil.integral x ∧ Nil.integral y ∧
      (∀ i j, IsZ (v i j)) ∧ IsZ h ∧ c = col x y v h := by
  refine ⟨fun i => c (.x i),fun j => c (.y j),fun i j => c (.pair i j),c .last,
    fun _ => hc.2 _,fun _ => hc.2 _,fun _ _ => hc.2 _,hc.2 _,?_⟩
  funext i
  cases i
  · exact hc.1
  all_goals rfl

lemma Whole.lattice {c : Letter (r+1) s → ℝ} (hc : Whole c) (Λ : ShearMatrix (r+1) s)
    (hΛ : (shear (r+1) s).Valid 1 (fun _ => Λ)) (hi : ∀ i j, IsZ (Λ i j)) :
    Whole (Λ *ᵥ c) := by
  constructor
  · have he (j) : Λ .base j = if Letter.base = j then 1 else 0 :=
      hΛ.off 0 .base j (by cases j <;> simp [shear,Letter.edge])
    simp [Matrix.mulVec,dotProduct,he,ite_mul,hc.1]
  intro i
  exact IsZ.sum (fun j => IsZ.mul (hi i j) (hc.2 j))

lemma image_square (u x : Vec (r+1)) (y : Vec s) (h : ℝ) :
    G.B u *ᵥ col x y (square x) h =
      col (u+x) (y + G.J (tail (u+x)) - G.J (tail x)) (square (u+x))
        ((G.B u *ᵥ col x y (square x) h) .last) := by
  funext i
  cases i with
  | base => exact G.apply_base _ _ _ _ _
  | x i => exact G.apply_x _ _ _ _ _ i
  | y j => exact G.apply_y _ _ _ _ _ j
  | pair i j =>
    rw [G.apply_pair]
    simp only [col,square,Pi.add_apply]
    ring
  | last => rfl

lemma before {v : Vec r} {a : Point r s} (ha : G.Admits v a) (t : ZMod p) (n : ℤ) :
    ∃ (c : Letter (r+1) s → ℝ) (h : ℝ),
      let T := (t.val:ℝ)/p+n
      let X : Vec (r+1) := Fin.cons T a.1
      Whole c ∧ G.B (input v t) *ᵥ c = col X a.2 (square X) h ∧ IsZ (h - T*G.phase a) := by
  let u := input v t
  let x : Vec (r+1) := Fin.cons (n:ℝ) (a.1-v)
  let y := (a.2 - G.J a.1) + G.J (tail x)
  let c := col x y (square x) 0
  have hx : Nil.integral x := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨n,by simp [x]⟩
    | succ i => simpa only [x,Fin.cons_succ] using ha.1 i
  have hJ := G.J_integral _ (tail_integral hx)
  have hy : Nil.integral y := fun j => IsZ.add (ha.2 j) (hJ j)
  have hwhole : Whole c := by
    refine ⟨rfl,?_⟩
    intro l
    cases l with
    | base => exact ⟨1,by simp [c,col]⟩
    | x i => exact hx i
    | y j => exact hy j
    | pair i j => exact square_integral hx i j
    | last => exact ⟨0,by simp [c,col]⟩
  have hx' : u+x = (Fin.cons ((t.val:ℝ)/p+n) a.1 : Vec (r+1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [u,input,x]
    | succ i => simp [u,input,x]
  have ht : tail (u+x) = a.1 := by
    rw [hx']
    ext; simp [tail]
  have hy' : y + G.J (tail (u+x)) - G.J (tail x) = a.2 := by
    rw [ht]
    unfold y
    abel
  refine ⟨c,(G.B u *ᵥ c) .last,hwhole,?_,?_⟩
  · have h := G.image_square u x y 0
    rw [hy',hx'] at h
    exact h
  have h := G.apply_last u x y 0 hx hy ⟨0,by simp⟩
  dsimp only at h
  rw [hy',ht] at h
  simpa only [c,phase,u,input,x,Fin.cons_zero] using! h

lemma implied_square (u x : Vec (r+1)) (y : Vec s) (v : Fin (r+1) → Fin (r+1) → ℝ)
    (h : ℝ) (hx : Nil.integral x) (hv : ∀ i j, IsZ (v i j)) (i j : Fin (r+1)) :
    IsZ ((G.B u *ᵥ col x y v h) (.pair i j) - (u+x) i * (u+x) j) := by
  rw [G.apply_pair,Pi.add_apply,Pi.add_apply,show
    v i j + u i*x j + u j*x i + u i*u j - (u i+x i)*(u j+x j) =
    v i j - x i*x j by ring]
  exact (hv i j).sub (IsZ.mul (hx i) (hx j))

#print axioms before
#print axioms implied_square
end Cyclic.Orders.NearFour.Gate
