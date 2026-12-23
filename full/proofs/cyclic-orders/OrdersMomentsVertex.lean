import OrdersMomentsNormalized
import OrdersMomentsStar

/-! The symbol of a vertex evaluation is the upper moment of its support.
Hence the formal reconstruction needs no division of integer weights. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Multi Row)
variable {k d e n L : ℕ} {I H : Type} [Fintype I] [AddCommGroup H]

def vertex (t : Word k) : Var k → ℤ :=
  fun j => j.elim 1 (fun i => if i ∈ t then 1 else 0)

lemma vertex_eval (t : Word k) (c : Params k H) : lin (vertex t) (tuple c) = slot t c := by
  rw [lin_tuple,Moments.slot_eq]
  simp [vertex,ite_smul,sum_ite_mem]

lemma vertex_span (t : Word k) : Span (axes (Var k)) (k+1) (vertex t) := by
  have h : ∀ i, (vertex t i).natAbs ≤ 1 := by
    rintro (_|i)
    · exact le_rfl
    · by_cases hi : i ∈ t <;> simp [vertex,hi]
  simpa [Var] using span_coeff h

lemma vertex_mon (t : Word k) (α : Multi k) :
    mon e (vertex t) α = if Moments.supp α ⊆ t then 1 else 0 := by
  have he : vertex t none = 1 := rfl
  rw [mon,he,one_pow,one_mul]
  split
  next h =>
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ t
    · simp [vertex,hi]
    have hz := Nat.eq_zero_of_not_pos (show ¬0 < α i from fun hp =>
      hi (h (mem_filter.mpr ⟨mem_univ _,hp⟩)))
    simp [hz]
  next h =>
    obtain ⟨i,hi,ht⟩ := not_subset.mp h
    apply prod_eq_zero (mem_univ i)
    rw [show vertex t (some i) = 0 by simp [vertex,ht], zero_pow (Nat.ne_of_gt (mem_filter.mp hi).2)]

lemma vertex_series (w : Word k → Row d) (t : Fin e → Var k) :
    series vertex w t = Moments.moment (Moments.supp (counts t)) w := by
  simp only [series_eq,table,vertex_mon,ite_smul,one_smul,zero_smul,Moments.moment,sum_filter]

omit [AddCommGroup H] in
lemma vertex_top {p : I → Var k → ℤ} {a : Params k H → I → Row d} (c : Params k H)
    (h : ∀ i, ∃ l r, Normal e i (table e p (a c)) l r)
    (w : Word k → Row d) (hw : ∀ u, Moments.moment u w = Top e p a u c) :
    series (e := e) vertex w = series p (a c) := by
  funext t
  rw [vertex_series,hw,Top,moments,if_pos ((Moments.supp_card _).trans (counts_le t)),
    series_eq,normal_collapse h (counts_le t)]

def symBits (e n r L : ℕ) := r + n^e + L

lemma Bounded.sym_le {p : I → Var k → ℤ} {u : I → Row d} (h : Bounded p u n L)
    (t : Fin e → Var k) (j : Fin d) :
    (series p u t j).natAbs ≤ 2^symBits e n (Fintype.card I) L := by
  rw [symBits,pow_add,pow_add,mul_assoc]
  exact (h.series_le t j).trans (Nat.mul_le_mul (Propagate.le_two _)
    (Nat.mul_le_mul_right _ (Propagate.le_two _)))

omit [AddCommGroup H] in
lemma top_bound {p : I → Var k → ℤ} {a : Params k H → I → Row d} (e : ℕ)
    (h : ∀ c, Bounded p (a c) n L) (u : Word k) (c : Params k H) (j : Fin d) :
    |(Top e p a u c j : ℝ)| ≤ 2^symBits e n (Fintype.card I) L := by
  unfold Top moments
  split
  next he =>
    obtain ⟨t,ht⟩ := mon_word ((Moments.degree_square u).le.trans he)
    dsimp only
    rw [← ht,← series_eq]
    simpa using (Nat.cast_le (α := ℝ)).mpr ((h c).sym_le t j)
  next => simp

def vertexBits (k e n r L : ℕ) := 1 + k + k + symBits e n r L

def loss (k : ℕ) := (k:ℝ) + Moments.volume k * Moments.commonCost k

theorem vertex_recovery [Fintype H] {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {η : ℝ} (hη : 0 ≤ η) (hsmall : Moments.Small k η)
    (h : ∀ c, Bounded p (a c) n L)
    (ht : ∀ i, pr (fun z : Params k H × H => ¬Test e p a i z.1 z.2) ≤ η) :
    ∃ (w : Params k H → Word k → Row d) (v : H → Fin d → ℝ),
      (∀ c t j, |w c t j| ≤ (2:ℤ)^vertexBits k e n (Fintype.card I) L) ∧
      (∀ j, IntegralLift (k-e) (vertexBits k e n (Fintype.card I) L) (fun x => v x j)) ∧
      pr (fun c => ¬(series (e := e) vertex (w c) = series p (a c) ∧
        ∀ j, Star e (fun t => w c t j) (fun x => v x j) c)) ≤ loss k * η := by
  let b := symBits e n (Fintype.card I) L
  let m := vertexBits k e n (Fintype.card I) L
  obtain ⟨w,v,hw,hw',hv,hgood⟩ := Moments.boolean_recovery hη (test_laws ht)
    (by positivity) (top_bound _ h) hsmall
  have he : (2:ℝ)^m = 2 * (Moments.volume k * (Moments.volume k * (2:ℝ)^b)) := by
    simp only [m,b,vertexBits,Moments.volume,pow_add,pow_one,mul_assoc]
  refine ⟨w,v,?_,fun j => IntegralLift.ofPrimitive hv he.ge j,?_⟩
  · intro c t j
    have hl : k+b ≤ m := by unfold m vertexBits b; omega
    have hh : |(w c t j : ℝ)| ≤ 2^m :=
      (hw' c t j).trans ((pow_add (2:ℝ) k b).ge.trans
        (pow_le_pow_right₀ (by norm_num) hl))
    exact_mod_cast hh
  rw [loss,add_mul]
  refine Moments.combine (normal_prob ht) hgood ?_
  intro c hx hy
  exact not_not.mpr ⟨vertex_top c (not_not.mp hx) (w c) (hw c),
    fun j => Star.ofMatches (not_not.mp hy) j⟩

end Reduce
#print axioms Reduce.vertex_recovery
end Cyclic.Orders.Agreement
end
