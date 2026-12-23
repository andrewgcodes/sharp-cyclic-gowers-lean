import SharpCoordSparseHeight
import CoordResolutionForms

/-!
# Universal sparse shift group
Usage interface for interpolation, filtration, continuity, and rational
unit-generator coordinates. The quadratic block only requires the samples
0, eᵢ and eᵢ + eⱼ, including the diagonal sample 2eᵢ.
-/
noncomputable section
namespace Cyclic.Sharp.Sparse.Shift
open Coord Finset
open Coord.Resolution (ev first second Quad)
set_option autoImplicit false
variable {ι κ : Type} {t : ι → ℕ} {r : ℕ} [DecidableEq ι] (τ : ι)

/-- The horizontal entries are independent of the shift parameter. The
centres have degree at most two, and only the designated one can carry
a nonzero second difference. -/
structure Shape (P : Vec r → Point κ t ℝ) : Prop where
  x : ∀ u, (P u).x = (P 0).x
  s : ∀ u, (P u).s = (P 0).s
  tcoord : ∀ u, (P u).tcoord = (P 0).tcoord
  v : ∀ i, Quad (fun u => (P u).v i)
  affine : ∀ i, i ≠ τ → second (fun u => (P u).v i) = 0

def interpolate (a : Vec r) (P : Vec r → Point κ t ℝ) : Elt κ t r where
  a := a
  p := P 0
  B i := first (fun u => (P u).v i)
  A := second (fun u => (P u).v τ)

lemma eval_interpolate (a : Vec r) {P : Vec r → Point κ t ℝ} (h : Shape τ P) (u : Vec r) :
    eval τ (interpolate τ a P) u = P u := by
  refine Point.eq_of_fields (h.x u).symm (h.s u).symm (h.tcoord u).symm ?_
  funext i
  have he : matrix τ (interpolate τ a P) i = second (fun v => (P v).v i) := by
    by_cases hi : i = τ
    · rw [hi,matrix_top]; rfl
    rw [matrix_other τ _ hi,h.affine i hi]
  change ev (matrix τ (interpolate τ a P) i) _ _ _ = _
  rw [he]
  exact (h.v i).eval _

lemma interpolate_op {P Q R : Vec r → Point κ t ℝ} (a b : Vec r)
    (hp : Shape τ P) (hq : Shape τ Q) (hr : Shape τ R)
    (h : ∀ u, R u = target (P (u+b)) (Q u)) :
    interpolate τ (a+b) R = op τ (interpolate τ a P) (interpolate τ b Q) := by
  refine ext_eval τ rfl ?_
  intro u
  rw [op_eval,eval_interpolate τ _ hr,eval_interpolate τ _ hp,eval_interpolate τ _ hq]
  exact h u

lemma eval_v (g : Elt κ t r) (i : ι) (u : Vec r) :
    (eval τ g u).v i = ev (matrix τ g i) (g.B i) (g.p.v i) u := rfl

lemma shape_eval (g : Elt κ t r) : Shape τ (eval τ g) where
  x _ := rfl
  s _ := rfl
  tcoord _ := rfl
  v i := ⟨matrix τ g i,g.B i,g.p.v i,fun _ => rfl⟩
  affine i hi := by
    funext q
    induction q using Sym2.ind with
    | _ j k =>
      simp only [Resolution.second_apply,eval_v,Resolution.ev_second,matrix_other τ g hi]

lemma interpolate_eval (g : Elt κ t r) :
    interpolate τ g.a (eval τ g) = g :=
  ext_eval τ rfl (eval_interpolate τ _ (shape_eval τ g))

/-- Explicit filtration in terms of binomial coefficients. -/
structure AtLevel (g : Elt κ t r) (n : ℕ) : Prop where
  active : 1 < n → g.a = 0
  horizontal : 1 < n → g.p.x = 0
  s : 1 < n → g.p.s = 0
  tcoord : 1 < n → g.p.tcoord = 0
  quad : 1 < n → g.A = 0
  constant : ∀ i, centerWt τ i < n → g.p.v i = 0
  linear : ∀ i, centerWt τ i < n+1 → g.B i = 0

variable [Fintype ι] [Fintype κ]

lemma level_iff (g : Elt κ t r) (n : ℕ) :
    (model κ t r τ).level n (pack τ g) ↔ AtLevel τ g n := by
  constructor
  · intro h
    have he (s : Slot κ t r) (hs : wt τ s < n) : get g s = 0 := by
      rw [← pack_key τ]; exact h _ (by rw [model_weight]; exact hs)
    refine ⟨fun hn => funext (fun j => he (.time j) hn), fun hn => funext (fun j => he (.x j) hn),
      fun hn => funext fun i => funext fun j => he (.s i j) hn,
      fun hn => funext fun i => funext fun j => he (.tc i j) hn,
      fun hn => funext fun q => he (.quad q) hn,fun i hi => he (.v i) hi,?_⟩
    intro i hi
    funext j
    apply he (.aff i j)
    change centerWt τ i - 1 < n
    have h2 : 2 ≤ centerWt τ i := by unfold centerWt; split <;> decide
    omega
  · intro h
    unfold Model.level
    refine keys τ (κ := κ) (t := t) (r := r) ?_
    intro s hs
    rw [pack_key]
    rw [model_weight] at hs
    cases s with
    | time j => exact congrFun (h.active hs) j
    | x j => exact congrFun (h.horizontal hs) j
    | s i j => exact congrFun (congrFun (h.s hs) i) j
    | tc i j => exact congrFun (congrFun (h.tcoord hs) i) j
    | quad q => exact congrFun (h.quad hs) q
    | v i => exact h.constant i hs
    | aff i j =>
      change centerWt τ i - 1 < n at hs
      exact congrFun (h.linear i (by omega)) j

lemma continuous_pack {α : Type} [TopologicalSpace α] {g : α → Elt κ t r}
    (h : ∀ s, Continuous (fun x => get (g x) s)) : Continuous (fun x => pack τ (g x)) :=
  continuous_pi fun i => h (order τ κ t r i)

lemma rational_pack {g : Elt κ t r} (h : ∀ s, ∃ q : ℚ, get g s = q) :
    ∀ j, ∃ q : ℚ, pack τ g j = q := fun i => h (order τ κ t r i)

lemma continuous_interpolate {α : Type} [TopologicalSpace α]
    {a : α → Vec r} {P : α → Vec r → Point κ t ℝ}
    (ha : Continuous a) (hx : ∀ k, Continuous (fun x => (P x 0).x k))
    (hs : ∀ i h, Continuous (fun x => (P x 0).s i h))
    (ht : ∀ i h, Continuous (fun x => (P x 0).tcoord i h))
    (hv : ∀ i u, Continuous (fun x => (P x u).v i)) :
    Continuous (fun x => pack τ (interpolate τ (a x) (P x))) := by
  apply continuous_pack
  intro s
  cases s with
  | time j => exact (continuous_apply j).comp ha
  | x k => exact hx k
  | s i j => exact hs i j
  | tc i j => exact ht i j
  | v i => exact hv _ _
  | aff i j => exact (hv i (axis j 1)).sub (hv i 0)
  | quad q =>
    induction q using Sym2.ind with
    | _ i j => exact (((hv τ (axis i 1 + axis j 1)).sub (hv τ (axis i 1))).sub
        (hv τ (axis j 1))).add (hv τ 0)

lemma rational_interpolate {a : Vec r} {P : Vec r → Point κ t ℝ}
    (ha : ∀ j, ∃ q : ℚ, a j = q) (hx : ∀ k, ∃ q : ℚ, (P 0).x k = q)
    (hs : ∀ i h, ∃ q : ℚ, (P 0).s i h = q)
    (ht : ∀ i h, ∃ q : ℚ, (P 0).tcoord i h = q)
    (hv : ∀ i u, integral u → ∃ q : ℚ, (P u).v i = q) :
    ∀ j, ∃ q : ℚ, pack τ (interpolate τ a P) j = q := by
  have he (j : Fin r) : integral (axis j 1) := by simpa using axis_int j 1
  apply rational_pack
  intro s
  cases s with
  | time j => exact ha j
  | x k => exact hx k
  | s i j => exact hs i j
  | tc i j => exact ht i j
  | v i => exact hv i 0 integral_zero
  | aff i j =>
    obtain ⟨a,ha⟩ := hv i _ (he j)
    obtain ⟨b,hb⟩ := hv i 0 integral_zero
    exact ⟨a-b,by simp [get,interpolate,first,ha,hb]⟩
  | quad q =>
    induction q using Sym2.ind with
    | _ i j =>
      have hij : integral (axis i 1 + axis j 1) := fun l => Resolution.IsZ.add (he i l) (he j l)
      obtain ⟨a,ha⟩ := hv τ _ hij
      obtain ⟨b,hb⟩ := hv τ _ (he i)
      obtain ⟨c,hc⟩ := hv τ _ (he j)
      obtain ⟨d,hd⟩ := hv τ 0 integral_zero
      exact ⟨a-b-c+d,by simp [get,interpolate,Resolution.second_apply,ha,hb,hc,hd]⟩

#print axioms interpolate_op
#print axioms level_iff
#print axioms continuous_interpolate
#print axioms rational_interpolate
#print axioms heights
end Cyclic.Sharp.Sparse.Shift
