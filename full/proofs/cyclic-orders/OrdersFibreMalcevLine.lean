import OrdersDescentMalcev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Order.Archimedean

/-! To extend an identity along a coordinate, pull back repeated
differences along every progression. After scaling by a rational
step, every denominator-th index is an integer point. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open Finset
set_option autoImplicit false
variable {d k : ℕ}

namespace GridExt

variable {X I : Type} {T : Directions X I}

lemma along_diffs (T : Directions X I) (u : ℤ → X) (i : I)
    (hu : ∀ n : ℤ, u (n+1) = T.move i (u n)) (f : X → ℝ) (m : ℕ) (x : ℤ) :
    integers.diffs (f ∘ u) (List.replicate m (1 : ℤ)) x =
      T.diffs f (List.replicate m i) (u x) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have he : integers.diff 1 (f ∘ u) = T.diff i f ∘ u := by
      funext n
      change f (u (n+1)) - f (u n) = f (T.move i (u n)) - f (u n)
      rw [hu]
    rw [List.replicate_succ,List.replicate_succ,Directions.diffs,Directions.diffs,he]
    exact ih _

lemma along {f : X → ℝ} (hf : T.Degree k f) (u : ℤ → X) (i : I) (hi : 1 ≤ T.wt i)
    (hu : ∀ n : ℤ, u (n+1) = T.move i (u n)) :
    curveGrading.deg k (f ∘ u) := by
  apply of_unit
  intro x
  rw [along_diffs T u i hu]
  apply hf
  rw [Directions.cost,List.map_replicate,List.sum_replicate,smul_eq_mul]
  exact (Nat.lt_succ_self k).trans_le (Nat.le_mul_of_pos_right _ hi)

lemma rational {F G : ℝ → ℝ} (a : ℚ)
    (hF : curveGrading.deg k (fun n : ℤ => F ((a:ℝ) * n)))
    (hG : curveGrading.deg k (fun n : ℤ => G ((a:ℝ) * n)))
    (h : ∀ z : ℤ, F z = G z) : F (a:ℝ) = G (a:ℝ) := by
  obtain ⟨p,_,hp⟩ := hF
  obtain ⟨q,_,hq⟩ := hG
  have hden : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hi : Function.Injective (fun t : ℤ => (↑((a.den:ℤ)*t) : ℝ)) := by
    intro x y he
    simp only [Int.cast_mul,Int.cast_natCast] at he
    exact Int.cast_injective (mul_left_cancel₀ hden he)
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨t,rfl⟩
    have ht : (a:ℝ) * ↑((a.den:ℤ)*t) = ↑(a.num*t) := by
      rw [Rat.cast_def,Int.cast_mul,Int.cast_natCast,← mul_assoc,div_mul_cancel₀ _ hden,
        Int.cast_mul]
    exact (hp _).symm.trans ((show F ((a:ℝ) * ↑((a.den:ℤ)*t)) =
      G ((a:ℝ) * ↑((a.den:ℤ)*t)) by rw [ht,h]).trans (hq _))
  simpa only [Int.cast_one,mul_one,he] using (hp 1).trans (he.symm ▸ (hq 1).symm :
    p.eval ((1:ℤ):ℝ) = G ((a:ℝ) * ((1:ℤ):ℝ)))

lemma real_line {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ a : ℝ, curveGrading.deg k (fun n : ℤ => F (a * n)))
    (hg : ∀ a : ℝ, curveGrading.deg k (fun n : ℤ => G (a * n)))
    (h : ∀ z : ℤ, F z = G z) : ∀ t, F t = G t := by
  have he := (Rat.denseRange_cast (𝕜 := ℝ)).equalizer hF hG
    (funext fun a => rational a (hf _) (hg _) h)
  exact congrFun he

lemma grid (P : Vec d → Prop) (h : ∀ x, integral x → P x)
    (line : ∀ x i, (∀ n : ℤ, P (Function.update x i (n:ℝ))) →
      ∀ t : ℝ, P (Function.update x i t)) : ∀ x, P x := by
  suffices ∀ s : Finset (Fin d), ∀ x : Vec d, (∀ j ∉ s, ∃ z : ℤ, x j = z) → P x from
    fun x => this univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x hx => h x (fun i => hx i (notMem_empty i))
  | @insert i s _ ih =>
    intro x hx
    suffices ∀ t, P (Function.update x i t) by simpa using this (x i)
    apply line
    intro n
    apply ih
    intro j hj
    by_cases he : j = i
    · exact ⟨n,by simp [he]⟩
    rw [Function.update_of_ne he]
    exact hx j (by simp [he,hj])

end GridExt
#print axioms GridExt.real_line
#print axioms GridExt.grid
end Cyclic.Orders.Nil.Malcev
end
