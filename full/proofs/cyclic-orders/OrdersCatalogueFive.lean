import OrdersCatalogueThree

/-! Match two actual endpoints against four catalogue choices.
All five pairs are retained in the support test. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]

def steps (t u : ZMod p) (x y z w : Edge p B) : Frame p B := ![raw B t u,x,y,z,w]
def coeff₅ (a : ℕ) : Fin 5 → ℤ := ![1,-(a:ℤ),a,-1,1]

theorem steps_bound {a : ℕ} (ha : 1 ≤ a) (i : Fin 5) : (coeff₅ a i).natAbs ≤ a := by
  fin_cases i <;> simp [coeff₅,ha]

variable {x y z w : Edge p B} {t u : ZMod p}
theorem steps_live {P : ZMod p → Prop} (ht : P t) (hu : P u)
    (hx : x.live P) (hy : y.live P) (hz : z.live P) (hw : w.live P) :
    ∀ i, (steps t u x y z w i).live P := by
  have he : (raw B t u).live P := ⟨ht,hu⟩
  intro i
  fin_cases i <;> first | exact he | exact hx | exact hy | exact hz | exact hw

theorem steps_value (a : ℕ) (t u : ZMod p) {f : ZMod p → V} {i j k l : V}
    (hx : x.reads f i) (hy : y.reads f j) (hz : z.reads f k) (hw : w.reads f l) :
    (Frame.word (steps t u x y z w) (coeff₅ a)).value f =
      Frame.scale (steps t u x y z w) • (f t-f u-(a • (i-j)+(k-l))) := by
  rw [Frame.evaluate _ _ _ ![f t-f u,i,j,k,l] (by
    intro n
    fin_cases n <;> first | exact raw_reads B t u f | exact hx | exact hy | exact hz | exact hw)]
  congr 1
  simp [Fin.sum_univ_succ,coeff₅,sub_eq_add_neg]
  abel

theorem steps_zero {X : Type} [AddCommGroup X] (F : X →+ V) {a : ℕ}
    {f : ZMod p → V} {b c i j : X} (h : f t-f u = F (a • b+c))
    (hx : x.reads f (F (b+i))) (hy : y.reads f (F i))
    (hz : z.reads f (F (c+j))) (hw : w.reads f (F j)) :
    (Frame.word (steps t u x y z w) (coeff₅ a)).value f = 0 := by
  rw [steps_value a t u hx hy hz hw,h,map_add,map_nsmul,map_add,map_add,
    add_sub_cancel_right,add_sub_cancel_right,sub_self,smul_zero]

#print axioms steps_zero
end Cyclic.Orders.Joint.Catalogue
end
