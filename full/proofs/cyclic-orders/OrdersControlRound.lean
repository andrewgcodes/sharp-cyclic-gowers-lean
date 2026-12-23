import OrdersControlRegular

/-!
# A compact set of representatives for stretched curves

At each original coordinate subtract the integer parts of all its
Newton coefficients, by right multiplication along that axis. Earlier
coordinates are unchanged. The discarded factor is lattice valued at
every integer, including the negative integers.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Finset
set_option autoImplicit false
variable {d n : ℕ} {G : Model d} {p : ℝ → Vec d}

abbrev Coeff (G : Model d) := ∀ i, Vec (G.w i+1)
def eval (G : Model d) (a : Coeff G) (t : ℝ) : Vec d := fun i => curve (a i) t

lemma eval_regular (a : Coeff G) : Regular G (eval G a) := fun i => degree_curve (a i)

def inside (f : ℝ → ℝ) (n : ℕ) := ∀ j : Fin (n+1), coeff f j ∈ Set.Icc (0:ℝ) 1

lemma round_one {f : ℝ → ℝ} (hf : uni.deg n f) :
    ∃ r : ℝ → ℝ, uni.deg n r ∧ (∀ z : ℤ, ∃ x : ℤ, r z = x) ∧ inside (fun s => f s + r s) n := by
  let a := fun j : Fin (n+1) => coeff f j
  let b := fun j => -⌊a j⌋
  refine ⟨curve (fun j => (b j : ℝ)),degree_curve (n := n+1) _,?_,?_⟩
  · intro z
    choose m hm using fun j : Fin (n+1) => bin_int j z
    exact ⟨∑ j, b j * m j,by simp only [curve,hm,Int.cast_sum,Int.cast_mul]⟩
  intro j
  have he : (fun s => f s + curve (fun i => (b i:ℝ)) s) =
      curve (fun i => a i + b i) := by
    have ht : curve a = f := newton hf
    funext s
    rw [← ht]
    simp [curve,add_mul,sum_add_distrib]
  rw [he,curve_coeff,show a j + b j = Int.fract (a j) by simp [b,Int.fract,sub_eq_add_neg]]
  exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

lemma round_axis (hp : Regular G p) (i : Fin d) :
    ∃ q, Regular G q ∧ (∀ z : ℤ, G.EquivMod (q z) (p z)) ∧
      inside (fun t => q t i) (G.w i) ∧ ∀ j, j < i → ∀ t, q t j = p t j := by
  obtain ⟨r,hr,hz,he⟩ := round_one (hp i)
  have ha : Regular G (fun t => axis i (r t)) := by
    intro j
    by_cases h : j = i
    · subst j
      simpa only [axis_self] using hr
    simp only [axis,if_neg h]
    exact uni.const _
  have hl (j : Fin d) (hj : j ≤ i) (t : ℝ) :
      G.mul (p t) (axis i (r t)) j = p t j + axis i (r t) j :=
    G.mul_low (G.level_one _) (G.axis_level i _) j (by have := G.sorted hj;omega)
  refine ⟨_,hp.mul ha,?_,?_,?_⟩
  · intro z
    obtain ⟨a,ha'⟩ := hz z
    exact (G.equiv_mul (by rw [ha'];exact axis_int _ _) _).symm
  · simpa only [hl i le_rfl,axis_self] using he
  intro j hj t
  rw [hl j hj.le,axis,if_neg hj.ne,add_zero]

lemma bounded_curve (hp : Regular G p) :
    ∃ q, Regular G q ∧ (∀ z : ℤ, G.EquivMod (q z) (p z)) ∧
      ∀ i, inside (fun t => q t i) (G.w i) := by
  have aux (k : ℕ) (hk : k ≤ d) :
      ∃ q, Regular G q ∧ (∀ z : ℤ, G.EquivMod (q z) (p z)) ∧
        ∀ i : Fin d, i.val < k → inside (fun t => q t i) (G.w i) := by
    induction k with
    | zero => exact ⟨p,hp,fun _ => .refl _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨r,hr,hz,hb⟩ := ih (by omega)
      let i : Fin d := ⟨k,hk⟩
      obtain ⟨q,hq,hz',hi,hl⟩ := round_axis hr i
      refine ⟨q,hq,fun z => (hz' z).trans (hz z),fun j hj => ?_⟩
      rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with h|h
      · subst j;exact hi
      simp only [hl j h]
      exact hb j h
  obtain ⟨q,hq,hz,hb⟩ := aux d le_rfl
  exact ⟨q,hq,hz,fun i => hb i i.isLt⟩

theorem Regular.reduce (hp : Regular G p) :
    ∃ (a : Coeff G) (γ : ℝ → Vec d), a ∈ Set.Icc 0 1 ∧ Regular G γ ∧
      (∀ z : ℤ, integral (γ z)) ∧ ∀ t, G.mul (eval G a t) (γ t) = p t := by
  obtain ⟨q,hq,hz,hb⟩ := bounded_curve hp
  let a := fun i (j : Fin (G.w i+1)) => coeff (fun s => q s i) j
  have he : eval G a = q := by
    funext t i
    exact congrFun (newton (f := fun s => q s i) (hq i)) t
  refine ⟨a,_,⟨fun i j => (hb i j).1,fun i j => (hb i j).2⟩,hq.inv.mul hp,hz,fun t => ?_⟩
  rw [he,G.mul_inv_cancel]

#print axioms Regular.reduce
end Cyclic.Orders.Nil.Period
