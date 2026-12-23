import OrdersBinDefs

noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {f : Vec d → ℝ} {c c' : Index G → ℝ}

/-- Sampling at the exponent itself gives a triangular system. -/
def node (a : Index G) : Vec d := fun i => (a.val i:ℝ)

def predecessors (a : Index G) :=
  univ.filter (fun b : Index G => (∑ i, b.val i) < ∑ i, a.val i)

lemma node_integral (a : Index G) : integral (node a) :=
  fun i => ⟨a.val i,by simp [node]⟩

lemma mon_node (a b : Index G) :
    mon b.val (node a) = (↑(∏ i, (a.val i).choose (b.val i)) : ℝ) := by
  simp only [mon,node,Period.bin_nat,Nat.cast_prod]

lemma mon_node_self (a : Index G) : mon a.val (node a) = 1 := by
  simp [mon_node]

lemma mon_node_off {a b : Index G} (hne : b ≠ a) (hp : b ∉ predecessors a) :
    mon b.val (node a) = 0 := by
  have he : ∃ i, a.val i < b.val i := by
    by_contra! h
    apply hp
    refine mem_filter.mpr ⟨mem_univ _,sum_lt_sum (fun i _ => h i) ?_⟩
    by_contra! h'
    exact hne (Subtype.ext (funext fun i => le_antisymm (h i) (h' i (mem_univ _))))
  obtain ⟨i,hi⟩ := he
  rw [mon_node,prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt hi),Nat.cast_zero]

lemma predecessor_induction {p : Index G → Prop}
    (h : ∀ a, (∀ b ∈ predecessors a, p b) → p a) (a : Index G) : p a := by
  apply (measure (fun b : Index G => ∑ i, b.val i)).wf.induction a
  intro b ih
  exact h b fun k hk => ih k (mem_filter.mp hk).2

lemma Represents.recover (h : Represents G f c) (a : Index G) :
    c a = f (node a) - ∑ b ∈ predecessors a, c b * mon b.val (node a) := by
  have hs : predecessors a ⊆ univ.erase a := by
    intro b hb
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (lt_irrefl _) (mem_filter.mp hb).2
  have he := sum_subset (f := fun b => c b * mon b.val (node a)) hs
    (fun b hb hba => by rw [mon_node_off (mem_erase.mp hb).1 hba,mul_zero])
  rw [h,he,← add_sum_erase _ _ (mem_univ a),mon_node_self,mul_one,add_sub_cancel_right]

theorem Represents.unique (h : Represents G f c) (h' : Represents G f c') : c = c' := by
  funext a
  induction a using predecessor_induction with
  | h a ih =>
    rw [h.recover a,h'.recover a]
    exact congrArg (f (node a) - ·) (sum_congr rfl fun b hb => by rw [ih b hb])

theorem Represents.integral (h : Represents G f c)
    (hf : ∀ x, Coord.integral x → ∃ z : ℤ, f x = z) (a : Index G) :
    ∃ z : ℤ, c a = z := by
  induction a using predecessor_induction with
  | h a ih =>
    obtain ⟨k,hk⟩ := hf _ (node_integral a)
    choose! z hz using ih
    refine ⟨k - ∑ b ∈ predecessors a, z b * (↑(∏ i, (a.val i).choose (b.val i)) : ℤ),?_⟩
    rw [h.recover a,hk,Int.cast_sub,Int.cast_sum]
    refine congrArg ((k:ℝ) - ·) (sum_congr rfl fun b hb => ?_)
    rw [hz b hb,mon_node,Int.cast_mul,Int.cast_natCast]

theorem represents_cont {X : Type} [TopologicalSpace X]
    {f : X → Vec d → ℝ} {c : X → Index G → ℝ} (h : ∀ y, Represents G (f y) (c y))
    (hf : ∀ x, Continuous fun y => f y x) (a : Index G) : Continuous (fun y => c y a) := by
  induction a using predecessor_induction with
  | h a ih =>
    simp_rw [fun y => (h y).recover a]
    exact (hf _).sub (continuous_finsetSum _ fun b hb => (ih b hb).mul continuous_const)

#print axioms Represents.recover
#print axioms Represents.unique
#print axioms Represents.integral
#print axioms represents_cont

end Cyclic.Orders.Nil.Bin
end
