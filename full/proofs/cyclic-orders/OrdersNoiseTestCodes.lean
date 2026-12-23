import OrdersNoiseSumRelations

/-! The counting condition below uses only sums of the
original noise alphabet. It makes sense in any abelian group,
without choosing a topology or a measure on the group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}


def collision (F : Ω → G) (v : Fin k → G) (w : Fin k → ℤ) :=
  ∃ a b : Fin k → Ω, ev v w = (∑ i, F (a i)) - ∑ i, F (b i)

def rich (B M : ℕ) (J : ℝ) (F : Ω → G) (X : α → G) (S : α → Prop) :=
  ∀ k, 1 ≤ k → k ≤ B → ∀ l : ℕ, 1 ≤ l → l ≤ M →
  ∀ v : Fin k → α, (∀ i, S (v i)) →
  ∀ D : Finset (Fin k → ℤ), 0 ∈ D →
    (∀ w : Fin k → ℤ, (∀ i, (w i).natAbs < l) → collision F (X ∘ v) w → w ∈ D) →
      k * Real.log l ≤ J + k*(1/1000) + Real.log D.card

def placed (P : Fin d → G) (W : Fin e → G) (Y : Fin q → G) (n : ℕ) (x : G) :=
  ∃ i, Mask.joint P W n (x-Y i)

def accepted [Fintype I] [Nonempty I] (m n : ℕ) (P : I → Fin d → G) (W : Fin e → G)
    (Y : Fin q → G) (X : α → G) (S : α → Prop) :=
  99/100 ≤ Cube.pr (fun a : Fin (m+1) → I => ∀ u,
    (∀ j, placed (P (a j)) W Y n (X u)) → S u)

variable [Fintype G] [Fintype Ω] [Nonempty Ω]
lemma letters (F : Ω → G) (k : ℕ) :
    Supported (convPow ((Law.unif Ω).map F) k) (fun x => ∃ a : Fin k → Ω, x = ∑ i, F (a i)) := by
  induction k with
  | zero =>
    rw [convPow_zero]
    exact support_zero ⟨Fin.elim0,by simp⟩
  | succ k ih =>
    rw [convPow_succ]
    refine support_conv ih (b:=fun y => ∃ i, y = F i) ?_ ?_
    · intro y hy
      obtain ⟨a,_,rfl⟩ := (Law.map_support _ _ y).mp hy
      exact ⟨a,rfl⟩
    rintro x y ⟨v,rfl⟩ ⟨a,rfl⟩
    refine ⟨Fin.cons a v,?_⟩
    rw [Fin.sum_univ_succ,add_comm]
    simp

theorem tested {Z : Law G} (F : Ω → G) (X : α → G) (S : α → Prop)
    (hZ : ∃ U, Z = ((Law.unif Ω).map F).conv U)
    (hH : ∀ k, 1 ≤ k → k ≤ B →
      (convPow Z k).H ≤ (convPow ((Law.unif Ω).map F) k).H + J)
    (hS : ∀ (l : ℕ) [NeZero l], l ≤ M → ∀ a, S a → Z.cost (segment l (X a)) ≤ 1/1000) :
    rich B M J F X S := by
  intro k hk hk' l hl hl' v hv D h₀ hd
  let _ : NeZero l := ⟨by omega⟩
  apply many (M:=l) hZ (hH k hk hk') (X ∘ v) (fun i => hS l hl' _ (hv i)) D h₀
  intro w hw g u hg hu he
  obtain ⟨a,ha⟩ := letters F k _ hu
  obtain ⟨b,hb⟩ := letters F k _ hg
  exact hd w hw ⟨a,b,by rw [← ha,← hb,he]⟩

#print axioms letters
#print axioms tested

end Cyclic.Orders.Joint.Smoothed
end
