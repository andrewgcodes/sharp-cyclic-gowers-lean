import OrdersReturnExactFourActive

/-! The test is linear in the measured displacement. Its component
depending jointly on the two edges is trilinear in active variables. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Start
variable {p n L d m e r s A t : ℕ} {B : ℝ}

variable [NeZero p] {X : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z : ZMod p → Vec m} {U : Vec d}

def term (X : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (P : BiAffine r s) (α : Form m) (h : Index p) : Form m :=
  P.eval (X h.1) (Y h.2) • α

omit [NeZero p] in
lemma term_apply (X : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (P : BiAffine r s) (α : Form m) (h : Index p) (l : Vec m) :
    term X Y P α h l = α l * P.eval (X h.1) (Y h.2) := by
  rw [term,LinearMap.smul_apply,smul_eq_mul,mul_comm]

omit [NeZero p] in
lemma sum_leading {I : Type} [Fintype I] {G : I → Index p → Form m}
    (h : ∀ i, ∃ T, Leading Z T (G i)) : ∃ T, Leading Z T (∑ i, G i) := by
  choose T A B he using h
  refine ⟨∑ i, T i,∑ i, A i,∑ i, B i,?_⟩
  intro a l
  simp only [Finset.sum_apply,LinearMap.sum_apply,he,Finset.sum_add_distrib]

omit [NeZero p] in
lemma add_leading {G J : Index p → Form m}
    (h : ∃ T, Leading Z T G) (h' : ∃ T, Leading Z T J) : ∃ T, Leading Z T (G+J) := by
  obtain ⟨T,A,B,he⟩ := h
  obtain ⟨T',A',B',he'⟩ := h'
  refine ⟨T+T',A+A',B+B',fun a l => ?_⟩
  simp only [Pi.add_apply,LinearMap.add_apply,he,he']
  ring

lemma term_leading (S : Stack n X Y U) (P : BiAffine r s) (α : Form S.m) :
    ∃ T, Leading S.Z T (term X Y P α) := by
  let T := α.smulRight (P.bil.compl₁₂ S.left S.right)
  refine ⟨T,fun a l => α l * (P.const + P.left (X a)),fun b l => α l * P.right (Y b),?_⟩
  intro h l
  simp only [term_apply,T,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.compl₁₂_apply,S.get_left,S.get_right,BiAffine.eval]
  ring

def axis (S : Stack n X Y U) (i : Fin d) : Form S.m :=
  ((round ((p:ℝ)*U i)):ℝ) • (LinearMap.proj S.clock : Form S.m) - LinearMap.proj (S.extra i)

def test (S : Stack n X Y U) (P : BiAffine r s) (Q : Fin d → BiAffine r s) :
    Index p → Form S.m :=
  term X Y P ((p:ℝ) • (LinearMap.proj S.clock : Form S.m)) +
    ∑ i, term X Y (Q i) (axis S i)

lemma test_leading (S : Stack n X Y U) (P : BiAffine r s) (Q : Fin d → BiAffine r s) :
    ∃ T, Leading S.Z T (test S P Q) :=
  add_leading (term_leading S _ _) (sum_leading (fun i => term_leading S (Q i) (axis S i)))

lemma test_apply (S : Stack n X Y U) (P : BiAffine r s) (Q : Fin d → BiAffine r s)
    (h : Index p) (l : Vec S.m) :
    test S P Q h l = l S.clock*p*P.eval (X h.1) (Y h.2) +
      ∑ i, shift p (U i) (l S.clock) (l (S.extra i)) * (Q i).eval (X h.1) (Y h.2) := by
  simp only [test,Pi.add_apply,Finset.sum_apply,LinearMap.sum_apply,LinearMap.add_apply,
    term_apply,axis,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,shift]
  rw [mul_comm (p:ℝ)]

#print axioms test_leading
#print axioms test_apply
end Start
end Cyclic.Orders.NearFour.Exact.Test
end
