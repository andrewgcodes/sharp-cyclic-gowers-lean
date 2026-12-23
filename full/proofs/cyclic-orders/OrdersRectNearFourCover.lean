import OrdersRectNearFourCD
import OrdersReturnNearFourWord

/-! Words based in one fibre with arbitrary prescribed horizontal value. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

variable {p n : ℕ} [Fact (Nat.Prime p)]

theorem word_cover (A : ZMod p → Prop) (h : eps n ≤ pr A)
    (hp : 2^(n+1) ≤ p) (u : ZMod p) :
    ∃ w : Formal (ZMod p), w.length ≤ 2^(n+1) ∧ w.eval id = u ∧
      ∀ x y, w (x,y) ≠ 0 → A x ∧ A y := by
  let R := fun l v => ∃ w : Formal (ZMod p), w.length ≤ l ∧ w.eval id = v ∧
      ∀ x y, w (x,y) ≠ 0 → A x ∧ A y
  refine Three.cover_induction A h hp R ⟨0,by simp,by simp,fun _ _ e => (e rfl).elim⟩ ?_ u
  rintro l v x y ⟨w,hw,rfl,ha⟩ hx hy
  refine ⟨w + Formal.edge x y,(Formal.length_add _ _).trans ?_,?_,?_⟩
  · rw [Formal.length_edge]
    exact Nat.add_le_add_right hw _
  · rw [Formal.eval_add,Formal.eval_edge]
    rfl
  · intro a b he
    by_cases eq : (a,b) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨hx,hy⟩
    apply ha a b
    have hh : Formal.edge x y (a,b) = 0 := by
      simp [Formal.edge,eq]
    simpa only [Pi.add_apply,hh,add_zero] using he

theorem fibre_cover {f : ZMod p → ℝ} (h : (Cube.values f).card ≤ 2^n)
    (hp : 2^(n+1) ≤ p) (u : ZMod p) :
    ∃ w : Formal (ZMod p), w.length ≤ 2^(n+1) ∧ w.eval id = u ∧ w.eval f = 0 := by
  let I := ↥(Cube.values f)
  have hI : Nonempty I := ⟨⟨_,Cube.value_mem f 0⟩⟩
  let P : I → ZMod p → Prop := fun i x => f x = i.val
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => pr (P i)) Finset.univ_nonempty
  have hmax := Cube.pr_union_bound (P := P) (fun j => hi j (Finset.mem_univ _))
  have hc : Counting.size I ≤ (2:ℝ)^n := by
    rw [Counting.size,Fintype.card_coe]
    exact_mod_cast h
  have hall : pr (fun x => ∃ i, P i x) = 1 := by
    have e : (fun x => ∃ i, P i x) = fun _ => True :=
      funext fun x => propext (iff_true_intro ⟨⟨_,Cube.value_mem f x⟩,rfl⟩)
    rw [e,Cube.pr_num,Cube.num_univ,div_self (Counting.size_pos _).ne']
  rw [hall] at hmax
  have hh : eps n ≤ pr (P i) := by
    rw [eps,div_le_iff₀ (by positivity),mul_comm]
    exact hmax.trans (mul_le_mul_of_nonneg_right hc (Cube.pr_range _).1)
  obtain ⟨w,hw,hu,ha⟩ := word_cover (P i) hh hp u
  have hg : w.Valid f := fun a b he => (ha a b he).1.trans (ha a b he).2.symm
  exact ⟨w,hw,hu,hg.eval_eq_zero f (fun _ _ h => h)⟩

#print axioms word_cover
#print axioms fibre_cover
end Cyclic.Orders.NearFour
end
