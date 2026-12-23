import OrdersControlNearFourLevel

/-! An integral left inverse on every target coordinate vector.
Its values off the embedded image do not need to preserve multiplication. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]

abbrev Wide := Vec ((raised P).dim m)

def sample (y : Wide P m) (z : ℝ) (q : Fin m) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ h : Fin (4-P.wt j),
    (raised P).matrix m y q (origin P i) ⟨j,h⟩ * bin h z

def path (y : Wide P m) (z : ℝ) := P.coords m (sample P m y z)

def time (i : ι) (hi : P.wt i < 3) (y : Wide P m) :=
  (raised P).matrix m y 0 (clockRow P i hi) (origin P i)

def extract (i : ι) (hi : P.wt i < 3) (y : Wide P m) : Jet (P.model m) :=
  (raw (P.model m)).decode (pack (P.model m) (time P m i hi y) (path P m y))

lemma sample_hom (x : Jet (P.model m)) (z : ℝ) :
    sample P m ((hom P m).toFun x) z = family P m x z := by
  funext q
  ext i j
  simp only [sample,hom_matrix,Matrix.of_apply]
  exact (at_family P m ((Source P m).level_one x)).recover q i j z

lemma path_hom (x : Jet (P.model m)) : path P m ((hom P m).toFun x) = atTime (P.model m) x := by
  funext z
  rw [path,sample_hom,family,P.coords_matrix]

lemma time_hom (i : ι) (hi : P.wt i < 3) (x : Jet (P.model m)) :
    time P m i hi ((hom P m).toFun x) = tick (P.model m) x := by
  rw [time,hom_matrix]
  exact (at_family P m ((Source P m).level_one x)).time 0 i hi

lemma extract_hom (i : ι) (hi : P.wt i < 3) (x : Jet (P.model m)) :
    extract P m i hi ((hom P m).toFun x) = x := by
  rw [extract,time_hom,path_hom]
  apply ext_ordered (P.model m)
  · simp [tick]
  intro z
  rw [atTime,Raw.encode_decode]
  exact value_pack _ (value_lower _ _) _ z

lemma extract_integral (i : ι) (hi : P.wt i < 3) (y : Wide P m) (hy : integral y) :
    integral (extract P m i hi y) := by
  have hm := ((raised P).matrix_integral m _).mp hy
  apply (raw (P.model m)).decode_integral
  refine integral_pack _ (hm _ _ _) fun n => P.coords_integral m ?_
  intro q u v
  choose a ha using fun h : Fin (4-P.wt v) => hm q (origin P u) ⟨v,h⟩
  choose c hc using fun h : Fin (4-P.wt v) => bin_int h n
  refine ⟨∑ h, a h * c h,?_⟩
  push_cast at hc
  simp only [sample,Matrix.of_apply,ha,hc,Int.cast_sum,Int.cast_mul]

#print axioms extract_hom
#print axioms extract_integral
end Clock
end Cyclic.Orders.NearFour
end
