import OrdersCoordDecoder
import OrdersCoordBracket

/-! Both genuine quotient metrics and their common Lie group realization. -/
noncomputable section
namespace Cyclic.Orders.Nil
open scoped ContDiff Manifold NNReal BigOperators commutatorElement
set_option autoImplicit false
variable {d : ℕ}

lemma Model.ofVec_pow (G : Model d) (x : Vec d) (n : ℕ) :
    G.ofVec (G.pow x n) = G.ofVec x ^ n := by
  induction n with
  | zero => rw [pow_zero, _root_.pow_zero]; rfl
  | succ n ih =>
    rw [Model.pow_succ, _root_.pow_succ, ← ih]
    rfl

lemma Model.linear_iff {N : ℕ} (G : Model d) (g : Vec d) :
    G.Linear N g ↔ G.ofVec g ^ N ∈ G.lattice := by
  rw [← G.ofVec_pow]
  rfl

namespace Model
variable (G : Model d)

def generator (i : Fin d) : Multiplicative ℝ →* G.Point where
  toFun t := G.ofVec (axis i t.toAdd)
  map_one' := by change G.ofVec (axis i 0) = G.ofVec 0; rw [axis_zero]
  map_mul' x y := congrArg G.ofVec (G.mul_axis i x.toAdd y.toAdd).symm

lemma generator_deriv (i : Fin d) :
    HasDerivAt (fun t : ℝ => G.ofVec.symm (G.generator i (Multiplicative.ofAdd t)))
      (show Vec d from G.basis i) 0 := by
  rw [basis_eq]
  exact axis_deriv i

lemma generator_adapted (x : Vec d) (j : ℕ) :
    G.ofVec x ∈ G.filtration j ↔
      ∀ i, G.w i < j → G.basis.repr (show G.Algebra from x) i = 0 := Iff.rfl

lemma presentation_iff (M : ℕ) : G.PresentationHeight M ↔
    ∀ i j k, ∃ n : ℤ, G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),
      G.generator j (Multiplicative.ofAdd 1)⁆ k = n ∧ |(n : ℝ)| ≤ M := by
  have he (i j : Fin d) : G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),
      G.generator j (Multiplicative.ofAdd 1)⁆ = G.comm (axis i 1) (axis j 1) :=
    congrArg G.ofVec.symm (G.comm_eq (axis i 1) (axis j 1)).symm
  simp only [he]
  constructor
  · intro h i j k
    obtain ⟨n,hn⟩ := G.comm_integral i j k
    exact ⟨n,hn,by rw [← hn]; exact h i j k⟩
  · intro h i j k
    obtain ⟨_,hn,hm⟩ := h i j k
    rwa [hn]

lemma dim_eq : Module.finrank ℝ G.Algebra = d := by
  rw [Module.finrank_eq_card_basis G.basis,Fintype.card_fin]

def factors (x : Vec d) : List G.Point :=
  List.ofFn fun i => G.generator i (Multiplicative.ofAdd (x i))

lemma factors_prod (x : Vec d) : (G.factors x).prod = G.ofVec x := by
  have h (n : ℕ) (hn : n ≤ d) : (List.ofFn (fun i : Fin n =>
      G.ofVec (axis (i.castLE hn) (x (i.castLE hn))))).prod = G.ofVec (cut x n) := by
    induction n with
    | zero => rw [cut_zero,List.ofFn_zero,List.prod_nil]; rfl
    | succ n ih =>
      rw [List.ofFn_succ_last,List.prod_append,List.prod_singleton,G.cut_succ x ⟨n,hn⟩]
      exact congrArg (fun z => z * G.ofVec (axis ⟨n,hn⟩ (x ⟨n,hn⟩))) (ih (by omega))
  have he := h d le_rfl
  rw [cut_full] at he
  exact he

def letter (u : Fin d × ℝ) : G.Point := G.generator u.1 (Multiplicative.ofAdd u.2)
def charge (u : Fin d × ℝ) : ℝ := |u.2|

lemma word_iff (x y : Vec d) (r : ℝ) :
    G.Chain isAxis x y r ↔ ∃ l : List (Fin d × ℝ),
      (l.map G.letter).prod * G.ofVec x = G.ofVec y ∧ (l.map charge).sum = r := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[],by simp,by simp⟩
    | @step y r _ b hb ih =>
      obtain ⟨l,he,hr⟩ := ih
      obtain ⟨i,t,rfl⟩ := hb
      refine ⟨(i,t)::l,?_,?_⟩
      · rw [List.map_cons,List.prod_cons,_root_.mul_assoc,he]; rfl
      rw [List.map_cons,List.sum_cons,hr,add_comm,norm_axis]; rfl
    | @back y r _ b hb ih =>
      obtain ⟨l,he,hr⟩ := ih
      obtain ⟨i,t,rfl⟩ := hb
      refine ⟨(i,-t)::l,?_,?_⟩
      · rw [List.map_cons,List.prod_cons,_root_.mul_assoc,he,G.inv_axis]; rfl
      rw [List.map_cons,List.sum_cons,hr,add_comm,norm_axis]
      simp [charge]
  · rintro ⟨l,he,rfl⟩
    induction l generalizing y with
    | nil =>
      simp only [List.map_nil,List.prod_nil,one_mul,Equiv.apply_eq_iff_eq] at he
      subst y
      exact .refl _
    | cons u l ih =>
      let z := G.ofVec.symm ((l.map G.letter).prod * G.ofVec x)
      have ez : (l.map G.letter).prod * G.ofVec x = G.ofVec z := rfl
      have hy : y = G.mul (axis u.1 u.2) z := by
        rw [List.map_cons,List.prod_cons,_root_.mul_assoc,ez] at he
        exact G.ofVec.injective he.symm
      rw [hy,List.map_cons,List.sum_cons,add_comm,show charge u = ‖axis u.1 u.2‖ from
        (norm_axis _ _).symm]
      exact (ih z ez).step ⟨_,_,rfl⟩

def qword : G.Space → G.Space → ℝ :=
  Quotient.lift₂ (fun x y : G.Point => G.wordDist x y)
    (fun _ _ _ _ hx hy => congrArg sInf (costs_congr (S := isAxis) (G := G)
      (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy)))

@[simp] lemma qword_project (x y : Vec d) :
    G.qword (G.project x) (G.project y) = G.wordDist x y := rfl

lemma qword_formula (x y : Vec d) :
    G.qword (G.project x) (G.project y) =
      sInf {r | ∃ l : List (Fin d × ℝ),
        QuotientGroup.mk ((l.map G.letter).prod * G.ofVec x) = G.project y ∧
          (l.map charge).sum = r} := by
  apply congrArg sInf
  ext r
  change r ∈ G.costs isAxis x y ↔ _
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨l,hl,hr⟩ := (G.word_iff _ _ _).mp hz
    exact ⟨l,by rw [hl]; exact G.project_eq.mpr he,hr⟩
  · rintro ⟨l,hl,hr⟩
    let z := G.ofVec.symm ((l.map G.letter).prod * G.ofVec x)
    exact ⟨z,(G.word_iff _ _ _).mpr ⟨l,rfl,hr⟩,G.project_eq.mp hl⟩

lemma qword_compare (x y : G.Space) :
    Dist.dist x y ≤ G.qword x y ∧ G.qword x y ≤ d * Dist.dist x y := by
  obtain ⟨x,rfl⟩ := G.project_surjective x
  obtain ⟨y,rfl⟩ := G.project_surjective y
  exact G.compare_word x y

lemma qword_self (x : G.Space) : G.qword x x = 0 := by
  have h := G.qword_compare x x
  simpa using le_antisymm h.2
    (by simpa using h.1 : d * Dist.dist x x ≤ G.qword x x)

lemma qword_comm (x y : G.Space) : G.qword x y = G.qword y x := by
  obtain ⟨x,rfl⟩ := G.project_surjective x
  obtain ⟨y,rfl⟩ := G.project_surjective y
  exact congrArg sInf (Set.ext (fun _ => ⟨costs_symm,costs_symm⟩))

lemma qword_triangle (x y z : G.Space) :
    G.qword x z ≤ G.qword x y + G.qword y z := by
  obtain ⟨x,rfl⟩ := G.project_surjective x
  obtain ⟨y,rfl⟩ := G.project_surjective y
  obtain ⟨z,rfl⟩ := G.project_surjective z
  apply sub_le_iff_le_add.mp
  apply le_csInf (G.word_costs_nonempty x y)
  intro a ha
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  exact le_csInf (G.word_costs_nonempty y z) (fun b hb =>
    sub_le_iff_le_add'.mpr (csInf_le (G.costs_bddBelow isAxis _ _) (costs_trans ha hb)))

lemma qword_open (s : Set G.Space) : IsOpen s ↔
    ∀ x ∈ s, ∃ ε > (0:ℝ), ∀ y, G.qword x y < ε → y ∈ s := by
  rw [G.qdist_open]
  constructor
  · intro h x hx
    obtain ⟨r,hr,he⟩ := h x hx
    exact ⟨r,hr,fun y hy => he y ((G.qword_compare x y).1.trans_lt hy)⟩
  · intro h x hx
    obtain ⟨r,hr,he⟩ := h x hx
    refine ⟨r/(1+d),by positivity,fun y hy => he y ?_⟩
    have h1 := (lt_div_iff₀ (by positivity : (0:ℝ) < 1 + d)).mp hy
    have hn : 0 ≤ G.qdist x y := (show 0 ≤ Dist.dist x y from _root_.dist_nonneg)
    apply (G.qword_compare x y).2.trans_lt
    change (d:ℝ) * G.qdist x y < _
    linarith

/-- The alternative metric is a definition, so the chain metric remains
the unique default instance on the quotient. -/
@[instance_reducible] def wordMetric : MetricSpace G.Space :=
  MetricSpace.ofDistTopology G.qword G.qword_self G.qword_comm G.qword_triangle G.qword_open
    (fun x y h => dist_le_zero.mp ((G.qword_compare x y).1.trans_eq h))

def WordLipschitz (L : ℝ≥0) (F : G.Space → ℂ) : Prop :=
  letI := G.wordMetric
  LipschitzWith L F

lemma word_lipschitz {L : ℝ≥0} {F : G.Space → ℂ} (h : LipschitzWith L F) :
    G.WordLipschitz L F := by
  have h' (x y : G.Space) : Dist.dist (F x) (F y) ≤ (L:ℝ)*G.qword x y :=
    (h.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left (G.qword_compare x y).1 L.coe_nonneg)
  let := G.wordMetric
  exact lipschitzWith_iff_dist_le_mul.mpr h'

/-- All geometric properties attached to a single ordered coordinate model. -/
structure Realized : Prop where
  lie : LieGroup 𝓘(ℝ,Vec d) ∞ G.Point
  conn : ConnectedSpace G.Point
  simply : SimplyConnectedSpace G.Point
  nilpotent : Group.IsNilpotent G.Point
  step : Group.nilpotencyClass G.Point ≤ G.step
  dim : Module.finrank ℝ G.Algebra = d
  discrete : DiscreteTopology G.lattice
  cocompact : CompactSpace G.Space
  first : G.filtration 0 = ⊤ ∧ G.filtration 1 = ⊤
  last : ∀ n, G.step+1 ≤ n → G.filtration n = ⊥
  decreasing : Antitone G.filtration
  comm : ∀ m n, ⁅G.filtration m,G.filtration n⁆ ≤ G.filtration (m+n)
  closed : ∀ n, IsClosed (G.filtration n : Set G.Point)
  connected : ∀ n, IsConnected (G.filtration n : Set G.Point)
  tangent : ∀ i, HasDerivAt
    (fun t : ℝ => G.ofVec.symm (G.generator i (Multiplicative.ofAdd t)))
    (show Vec d from G.basis i) 0
  ordered : ∀ x, (G.factors x).prod = G.ofVec x
  integer : ∀ x, (G.factors x).prod ∈ G.lattice ↔ integral x
  adapted : ∀ x n, (G.factors x).prod ∈ G.filtration n ↔ ∀ i, G.w i < n → x i = 0
  lie_height : ∀ i j k, RatHeight 1 (G.basis.repr ⁅G.basis i,G.basis j⁆ k)
  group_height : ∀ i j k, ∃ n : ℤ, G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),
      G.generator j (Multiplicative.ofAdd 1)⁆ k = n ∧ |(n:ℝ)| ≤ 1

theorem realized (h : G.Rationality 1) (hp : G.PresentationHeight 1) : G.Realized where
  lie := inferInstance
  conn := inferInstance
  simply := inferInstance
  nilpotent := inferInstance
  step := G.class_le
  dim := G.dim_eq
  discrete := inferInstance
  cocompact := inferInstance
  first := ⟨G.filtration_zero,G.filtration_one⟩
  last _ := G.filtration_end
  decreasing := G.filtration_antitone
  comm := G.filtration_comm
  closed := G.filtration_closed
  connected := G.filtration_connected
  tangent := G.generator_deriv
  ordered := G.factors_prod
  integer x := by rw [factors_prod]; rfl
  adapted x n := by rw [factors_prod]; rfl
  lie_height := (G.rationality_iff 1).mp h
  group_height := by simpa using (G.presentation_iff 1).mp hp
end Model

#print axioms Model.factors_prod
#print axioms Model.qword_formula
#print axioms Model.wordMetric
#print axioms Model.realized
end Cyclic.Orders.Nil
