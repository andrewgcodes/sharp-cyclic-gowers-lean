import OrdersCommonDefs
import OrdersShortAgreementDiff

/-! Subset sums as integral linear forms. Independent increments may
act in the same coordinate. Each form omitting any selected coordinate
contributes zero to the mixed difference. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Pattern
open Finset Propagate
open scoped Classical
set_option autoImplicit false

variable {m j k e L : ℕ} {H X : Type} [AddCommGroup H] [AddCommGroup X]

def read (H : Type) [AddCommGroup H] (u : Word m) : (Fin m → H) →+ H where
  toFun y := ∑ i ∈ u, y i
  map_zero' := by simp
  map_add' := by simp [sum_add_distrib]

def tests (H : Type) [AddCommGroup H] (m : ℕ) : Finset ((Fin m → H) →+ H) :=
  univ.image (read H (m := m))

lemma tests_size : (tests H m).card ≤ 2^m :=
  card_image_le.trans_eq (by simp [Word])

def expression (f : Word m → H → ℝ) (y : Fin m → H) : ℝ :=
  ∑ u, f u (read H u y)

def moment (f : Word m → H → ℝ) (τ : Fin j → Fin m) (x : H) : ℝ :=
  ∑ u, if ∀ i, τ i ∈ u then f u x else 0

def increments (τ : Fin j → Fin m) (t : Fin j → H) (i : Fin j) : Fin m → H :=
  Pi.single (τ i) (t i)

lemma read_increment (u : Word m) (τ : Fin j → Fin m) (t : Fin j → H) (i : Fin j) :
    read H u (increments τ t i) = if τ i ∈ u then t i else 0 := by
  change (∑ l ∈ u, Pi.single (τ i) (t i) l) = _
  simp only [Pi.single_apply, sum_ite_eq']

lemma delta_comp (f : H → ℝ) (φ : X →+ H) (t : Fin k → X) (x : X) :
    delta (fun y => f (φ y)) t x = delta f (fun i => φ (t i)) (φ x) := by
  simp only [delta,slot,Gowers.vertex,map_add,map_sum]

lemma delta_sum {ι : Type} [Fintype ι] (f : ι → H → ℝ) (t : Fin k → H) (x : H) :
    delta (fun y => ∑ i, f i y) t x = ∑ i, delta (f i) t x := by
  simp only [delta,alt,Finset.smul_sum]
  rw [sum_comm]

lemma delta_inactive (f : H → ℝ) (t : Fin k → H) (x : H) (i : Fin k) (hi : t i = 0) :
    delta f t x = 0 := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [← Fin.cons_self_tail t,delta_cons]
    cases i using Fin.cases with
    | zero => rw [hi,add_zero,sub_self]
    | succ i =>
      have he : Fin.tail t i = 0 := hi
      rw [ih _ _ i he,ih _ _ i he,sub_zero]

lemma mixed_difference (f : Word m → H → ℝ) (τ : Fin j → Fin m) (t : Fin j → H) :
    delta (expression f) (increments τ t) 0 = delta (moment f τ) t 0 := by
  unfold expression moment
  rw [delta_sum (fun u y => f u (read H u y)),
    delta_sum (fun u x => if ∀ i, τ i ∈ u then f u x else 0)]
  apply sum_congr rfl
  intro u _
  rw [delta_comp, map_zero]
  by_cases hu : ∀ i, τ i ∈ u
  · simp only [if_pos hu,read_increment,if_pos (hu _)]
  simp only [if_neg hu]
  obtain ⟨i,hi⟩ := not_forall.mp hu
  rw [delta_inactive _ _ _ i (by rw [read_increment,if_neg hi])]
  simp [delta,alt]

lemma mem_points {x : H} {q : Params k H} :
    x ∈ points q ↔ x = q.2 ∨ ∃ i, x = q.1 i := by
  simp [points,inputs,args]

lemma base_mem (q : Params k H) : q.2 ∈ points q := mem_points.mpr (.inl rfl)

lemma step_mem (q : Params k H) (i : Fin k) : q.1 i ∈ points q :=
  mem_points.mpr (.inr ⟨i,rfl⟩)

lemma subset_inputs (u : Word m) (q : Params k (Fin m → H)) :
    points (fun i => read H u (q.1 i),read H u q.2) ⊆ inputs (tests H m) ∅ q := by
  have h (x : Fin m → H) : read H u x ∈ args (tests H m) x :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ u))
  intro x hx
  rcases mem_points.mp hx with rfl|⟨i,rfl⟩
  · exact mem_union_right _ (h q.2) |> mem_union_left _
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h _⟩)

lemma mixed_args (τ : Fin j → Fin m) (t : Fin j → H) (x : H) (w : Word j) :
    ∀ z ∈ ∅ ∪ args (tests H m) (slot w (increments τ t,0)), Span (points (t,x)) j z := by
  intro z hz
  rw [empty_union] at hz
  obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hz
  obtain ⟨u,_,rfl⟩ := mem_image.mp hφ
  simp only [slot,Gowers.vertex,zero_add,map_sum,read_increment]
  have h (i : Fin j) : Span (points (t,x)) 1 (if τ i ∈ u then t i else 0) := by
    split
    · exact Span.atom (step_mem (t,x) i)
    exact Span.nil
  exact (Span.sum (s := w) (fun i _ => h i)).mono (by simpa using card_le_univ w)

lemma shifted_points (t : Fin j → H) (x : H) :
    points (Fin.cons x t,0) ⊆ insert 0 (points (t,x)) := by
  intro z hz
  rcases mem_points.mp hz with rfl|⟨i,rfl⟩
  · exact mem_insert_self _ _
  apply mem_insert_of_mem
  cases i using Fin.cases with
  | zero => exact base_mem (t,x)
  | succ i => exact step_mem (t,x) i

#print axioms mixed_difference
#print axioms mixed_args
end Cyclic.Orders.Agreement.Pattern
