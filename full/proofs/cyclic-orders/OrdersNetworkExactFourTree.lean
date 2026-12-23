import OrdersNetworkExactFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}

private def halves (k : ℕ) : Fin (2^(k+1)) ≃ Fin (2^k+2^k) :=
  finCongr (by rw [pow_succ,mul_two])

lemma sign_succ (k) : sign (k+1) = Fin.append (sign k) (fun i => -sign k i) ∘ halves k := rfl

lemma leaf_succ (k) (w : Tree ω k × Tree ω k) :
    leaf (k+1) w = Fin.append (leaf k w.1) (leaf k w.2) ∘ halves k := rfl

lemma halves_zero (k : ℕ) : halves k 0 = (0 : Fin (2^k)).castAdd (2^k) := Fin.ext rfl

@[simp] lemma sign_zero (k : ℕ) : sign k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sign_succ,Function.comp_apply,halves_zero,Fin.append_left,ih]

lemma sign_abs (k) (i) : |sign k i| = 1 := by
  induction k with
  | zero => exact abs_one
  | succ k ih =>
    rw [sign_succ,Function.comp_apply]
    generalize halves k i = j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left,ih]
    | right j => rw [Fin.append_right,abs_neg,ih]

@[simp] lemma leaf_zero (k : ℕ) (w : Tree ω k) : leaf k w 0 = first k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change leaf (k+1) (w : Tree ω k × Tree ω k) 0 = first k (w : Tree ω k × Tree ω k).1
    rw [leaf_succ,Function.comp_apply,halves_zero,Fin.append_left,ih]

lemma walk_sum (X : ω → G) (k) (w : Tree ω k) :
    walk X k w = ∑ i, sign k i • X (leaf k w i) := by
  induction k with
  | zero => change X w = ∑ _ : Fin 1, (1:ℤ) • X w
            simp
  | succ k ih =>
    rw [walk_succ,diff,ih,ih,← Equiv.sum_comp (halves k).symm,Fin.sum_univ_add]
    simp only [sign_succ,leaf_succ,Function.comp_apply,Equiv.apply_symm_apply,
      Fin.append_left,Fin.append_right,neg_smul,sum_neg_distrib,sub_eq_add_neg]

def resample (k : ℕ) : Tree ω k → ω → Tree ω k :=
  Nat.rec (motive:=fun k => Tree ω k → ω → Tree ω k) (fun _ x => x)
    (fun _ f w x => (f w.1 x,w.2)) k

@[simp] lemma first_resample (k : ℕ) (w : Tree ω k) (x) :
    first k (resample k w x) = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

lemma leaf_resample (k : ℕ) (w : Tree ω k) (x i) (hi : i ≠ 0) :
    leaf k (resample k w x) i = leaf k w i := by
  induction k with
  | zero => exact (hi (Subsingleton.elim (α:=Fin 1) _ _)).elim
  | succ k ih =>
    change leaf (k+1) (resample k (w : Tree ω k × Tree ω k).1 x,w.2) i =
      leaf (k+1) (w : Tree ω k × Tree ω k) i
    rw [leaf_succ,leaf_succ,Function.comp_apply,Function.comp_apply]
    have hn := (halves k).injective.ne hi
    rw [halves_zero] at hn
    generalize halves k i = j at hn ⊢
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      exact ih _ j (fun e => hn (by rw [e]))
    | right j => rw [Fin.append_right,Fin.append_right]

variable [Fintype ω] {μ : Law ω}

lemma leaf_supported {w : Tree ω k} (hw : 0 < (powerLaw μ k).mass w) (i) :
    0 < μ.mass (leaf k w i) := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    obtain ⟨hu,hv⟩ := (Law.prod_pos (powerLaw μ k) (powerLaw μ k) _ _).mp hw
    rw [leaf_succ,Function.comp_apply]
    generalize halves k i = j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left];exact ih hu j
    | right j => rw [Fin.append_right];exact ih hv j

lemma resample_slot (μ : Law ω) (X : ω → G) (k) :
    Balls.slot μ X (powerLaw μ k) (walk X k) (resample k) := by
  induction k with
  | zero =>
    change Balls.slot μ X μ X (fun _ a => a)
    exact ⟨fun f => by simp,Or.inl (fun _ _ _ => rfl)⟩
  | succ k ih => exact ih.fst

lemma first_fibre (μ : Law ω) (k) (bad : Tree ω k → Prop) (δ : ℝ)
    (h : ∀ w, 0 < (powerLaw μ k).mass w → μ.probability (fun a => bad (resample k w a)) ≤ δ) :
    (powerLaw μ k).probability bad ≤ δ := by
  have he := (resample_slot μ (fun _ => (0:ℤ)) k).1 (fun w => if bad w then (1:ℝ) else 0)
  rw [Law.avg_swap] at he
  exact he.symm.trans_le ((powerLaw μ k).avg_of_le h)

#print axioms walk_sum
#print axioms first_fibre

end Cyclic.Orders.NearFour.Exact
end
