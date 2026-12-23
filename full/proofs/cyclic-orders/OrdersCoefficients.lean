import OrdersCoefficientsChain

/-! Coefficient height at every positive cube order, uniformly over
finite abelian domains. A single list and a single scalar denominator
work throughout the retained input set. The length of the list, bit
limit, cost and retention are independent of the group order. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

theorem capture (s : ℕ) : Capture s :=
  capture_of_chain (fun j _ _ => chain_return j)

theorem rational_height (k : ℕ) : RationalHeight k :=
  height_of_capture (fun j _ => capture j)

theorem integral_zero : IntegralHeight 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n L d t hn hl hd H V _ _ _ _ B _ A q P _ h
  let S := fun x => A x ∧ Thick B t (IBox L P) (q x)
  refine ⟨S,d,1,P,fun _ h => h.1,?_,by simpa using hd,Nat.one_pos,Nat.one_le_two_pow,
    fun i => Or.inr ⟨i,rfl⟩,?_⟩
  · rw [one_mul,← show pr (fun z : Params 0 H => S z.2) = pr S by
      rw [Cube.pr_pair (fun (_ : Return.Steps 0 H) x => S x),Law.avg_const]]
    apply h.trans (Cube.pr_mono ?_)
    rintro ⟨u,x⟩ ⟨ha,hq⟩
    refine ⟨by simpa [slot,Gowers.vertex] using ha ∅,?_⟩
    have hz : (univ : Finset (Word 0)) = {∅} :=
      Finset.ext fun w => by rw [mem_singleton]; exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
    rw [alt,hz,sum_singleton,card_empty,pow_zero,one_smul] at hq
    simpa [slot,Gowers.vertex] using hq
  · intro x hx
    simp only [pow_one,Nat.cast_one,inv_one,one_smul]
    exact hx.2.mono (Nat.le_mul_of_pos_left _ (by omega)) (fun _ h => h)

theorem integral_height (k : ℕ) : IntegralHeight k := by
  cases k with
  | zero => exact integral_zero
  | succ k => exact integral_of_rational (rational_height (k+1))

theorem metric_height (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L d t : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (B : Balls V), Short.Lift.Stable B →
      ∀ (A : H → Prop) (q : H → V) (P : Fin d → V), symbols A q ≤ 2^L →
        eps n ≤ pr (event (k := k) A q (Thick B t (IBox L P))) →
        ∃ (S : H → Prop) (r N : ℕ) (U : Fin r → V), (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧
          r ≤ L^C ∧ 0 < N ∧ N ≤ 2^(L^C) ∧ (∀ i, source A q P (U i)) ∧
          ∀ x, S x → Thick B (L^C*t) (IBox (L^C) (fun i => (N:ℚ)⁻¹ • U i)) (q x) :=
  integral_height k

theorem box_height (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (A : H → Prop) (q : H → V) (P : Fin d → V), symbols A q ≤ 2^L →
        eps n ≤ pr (event (k := k) A q (IBox L P)) →
        ∃ (S : H → Prop) (r N : ℕ) (U : Fin r → V), (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧
          r ≤ L^C ∧ 0 < N ∧ N ≤ 2^(L^C) ∧ (∀ i, source A q P (U i)) ∧
          ∀ x, S x → IBox (L^C) (fun i => (N:ℚ)⁻¹ • U i) (q x) := by
  obtain ⟨C,hC,h⟩ := metric_height k
  refine ⟨C,hC,?_⟩
  intro n L d hn hl hd H V _ _ _ _ A q P hs hq
  let B := Short.Individual.exactBalls V
  have hB : Short.Lift.Stable B := by
    intro c t x hx
    change x = 0 at hx
    change c • x = 0
    rw [hx,smul_zero]
  have he : eps n ≤ pr (event (k := k) A q (Thick B 0 (IBox L P))) :=
    hq.trans (Cube.pr_mono (event_mono (fun _ h => h)
      (fun x hx => ⟨x,hx,by rw [sub_self]; exact B.zero _⟩)))
  obtain ⟨S,r,N,U,hS,hp,hr,hN,hb,hu,hfit⟩ := h hn hl hd B hB A q P hs he
  refine ⟨S,r,N,U,hS,hp,hr,hN,hb,hu,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hfit x hx
  have hxy : q x = y := sub_eq_zero.mp he
  rwa [hxy]

theorem exact_height (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L : ℕ}, 2 ≤ n → n ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (A : H → Prop) (q : H → V), symbols A q ≤ 2^L →
        eps n ≤ pr (exactCube (d := k) A q) →
        ∃ (S : H → Prop) (r N : ℕ) (u : Fin r → H), (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧
          r ≤ L^C ∧ 0 < N ∧ N ≤ 2^(L^C) ∧ (∀ i, A (u i)) ∧
          ∀ x, S x → ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ 2^(L^C)) ∧
            q x = ∑ i, z i • ((N:ℚ)⁻¹ • q (u i)) := by
  obtain ⟨C,hC,h⟩ := box_height k
  refine ⟨C,hC,?_⟩
  intro n L hn hl H V _ _ _ _ A q hs hq
  have he : eps n ≤ pr (event (k := k) A q (IBox L (Fin.elim0 : Fin 0 → V))) := by
    apply hq.trans (Cube.pr_mono ?_)
    intro x hx
    exact ⟨hx.1,by rw [hx.2]; exact IBox.zero _ _⟩
  obtain ⟨S,r,N,U,hS,hp,hr,hN,hb,hu,hfit⟩ := h hn hl (Nat.zero_le _) A q _ hs he
  have ho (i) : ∃ x, A x ∧ q x = U i := by
    rcases hu i with h|⟨j,_⟩
    · exact h
    · exact Fin.elim0 j
  choose u ha hv using ho
  refine ⟨S,r,N,u,hS,hp,hr,hN,hb,ha,?_⟩
  intro x hx
  simp only [hv]
  exact hfit x hx

#print axioms capture
#print axioms rational_height
#print axioms integral_height
#print axioms metric_height
#print axioms box_height
#print axioms exact_height
end Cyclic.Orders.Coefficients
end
