import OrdersNoiseScaleTypical

/-! A list separated at the error radius can be extended
as long as some point lies outside its signed span. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}
variable {X : α → G} {S : α → Prop}

section
def Free (π : Vec r →+ G) (H : ℝ) (v : Fin k → G) :=
  ∀ w : Fin k → ℤ, (∀ i, (w i).natAbs ≤ 1) → Close π H (ev v w) → w = 0

def Covers (π : Vec r →+ G) (H : ℝ) (v : Fin k → G) (x : G) :=
  ∃ w : Fin k → ℤ, (∀ i, (w i).natAbs ≤ 1) ∧ Close π H (x - ev v w)

lemma extend_free {v : Fin k → G} {x : G} (hv : Free π H v)
    (hx : ¬ Covers π H v x) : Free π H (Fin.cons x v) := by
  intro w hw he
  let u (i : Fin k) := w i.succ
  have hu : ∀ i, (u i).natAbs ≤ 1 := fun i => hw i.succ
  rw [ev,Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero,Fin.cons_succ] at he
  change Close π H (w 0 • x + ev v u) at he
  have := hw 0
  rcases show w 0 = -1 ∨ w 0 = 1 ∨ w 0 = 0 by omega with hm|hp|hz
  · rw [hm,neg_one_smul] at he
    exact False.elim (hx ⟨u,hu,by simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using he.neg⟩)
  · rw [hp,one_smul] at he
    apply False.elim
    refine hx ⟨-u,by simpa using hu,?_⟩
    simpa only [ev,Pi.neg_apply,neg_smul,sum_neg_distrib,sub_neg_eq_add] using he
  rw [hz,zero_smul,zero_add] at he
  have hz' := hv u hu he
  funext i
  exact Fin.cases hz (fun j => congrFun hz' j) i

#print axioms extend_free
end

/-! If the signed span has yet to cover the sample,
the list can grow. The binary alphabet bounds its final
length by twice the entropy budget. -/
section
theorem build (π : Vec r →+ G) (H : ℝ) (X : α → G) (S : α → Prop) (m : ℕ) :
    (∃ (k : ℕ) (v : Fin k → α), k < m ∧ (∀ i, S (v i)) ∧ Free π H (X ∘ v) ∧
      ∀ u, S u → Covers π H (X ∘ v) (X u)) ∨
    (∃ v : Fin m → α, (∀ i, S (v i)) ∧ Free π H (X ∘ v)) := by
  induction m with
  | zero => exact Or.inr ⟨Fin.elim0,fun i => i.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    rcases ih with ⟨k,v,hk,hv,hf,he⟩|⟨v,hv,hf⟩
    · exact Or.inl ⟨k,v,by omega,hv,hf,he⟩
    by_cases hc : ∀ u, S u → Covers π H (X ∘ v) (X u)
    · exact Or.inl ⟨m,v,by omega,hv,hf,hc⟩
    push Not at hc
    obtain ⟨u,hu,hn⟩ := hc
    refine Or.inr ⟨Fin.cons u v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hu
      | succ i => simpa using hv i
    rw [show X ∘ Fin.cons u v = Fin.cons (X u) (X ∘ v) from by
      funext i
      cases i using Fin.cases <;> simp]
    exact extend_free hf hn

theorem free_limit (h : relations π B M H J X S) (hm : 2 ≤ M)
    {v : Fin k → α} (hv : ∀ i, S (v i)) (hf : Free π H (X ∘ v))
    (hk : 1 ≤ k) (hk' : k ≤ B) : (k:ℝ) ≤ 2*J := by
  have hh := h k hk hk' 2 (by decide) hm v hv {0} (by simp)
    (fun w hw he => mem_singleton.mpr (hf w (fun i => Nat.le_of_lt_succ (hw i)) he))
  rw [card_singleton,Nat.cast_one,Real.log_one,Nat.cast_ofNat] at hh
  have hlo : (501:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k),hh]

#print axioms build
#print axioms free_limit
end

end Cyclic.Orders.Joint.Smoothed
end
