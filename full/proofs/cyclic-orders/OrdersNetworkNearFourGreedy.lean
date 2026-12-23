import OrdersNetworkNearFourPower

/-! Greedy masking on a growing family of supports. Each unsuccessful
stage pays at least ε in entropy, even when the cost is a supremum. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

lemma ent_map_le {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (f : α → β) :
    (μ.map f).H ≤ μ.H := by
  change μ.ent f ≤ μ.H
  simpa only [Law.ent_id] using
    μ.ent_le (X:=fun x => x) (Y:=f) (fun _ _ h => congrArg f h)

lemma cost_bound (P Q : Law G) : P.cost Q ≤ Q.H := by
  apply sub_le_iff_le_add'.mpr
  rw [← Law.prod_H]
  exact ent_map_le _ _

lemma support_conv {a b c : G → Prop} (ha : Supported P a) (hb : Supported Q b)
    (hc : ∀ x y, a x → b y → c (x+y)) : Supported (P.conv Q) c := by
  intro z hz
  obtain ⟨⟨x,y⟩,h,rfl⟩ := ((P.prod Q).map_support (fun w => w.1+w.2) z).mp hz
  rw [Law.prod_mass] at h
  exact hc _ _ (ha x (pos_of_mul_pos_left h (Q.nn y))) (hb y (pos_of_mul_pos_right h (P.nn x)))

lemma support_zero (h : s 0) : Supported (Law.pure 0) s := by
  intro x hx
  by_cases e : (0:G) = x
  · exact e ▸ h
  simp [Law.pure,e] at hx

def cap (Z : Law G) (s : G → Prop) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ X : Law G, Supported X s ∧ r = Z.cost X})

lemma cap_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ X : Law G, Supported X s → Z.cost X ≤ c) :
    cap Z s ≤ c := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl|⟨X,hX,rfl⟩)
  · exact hc
  · exact h X hX

lemma cap_bound (Z : Law G) (s : G → Prop) :
    BddAbove (insert 0 {r : ℝ | ∃ X : Law G, Supported X s ∧ r = Z.cost X}) := by
  refine ⟨Real.log (Fintype.card G),?_⟩
  rintro r (rfl|⟨X,hX,rfl⟩)
  · exact Z.H_nonneg.trans Z.H_card
  · exact (cost_bound Z X).trans X.H_card

lemma cap_nn (Z : Law G) (s : G → Prop) : 0 ≤ cap Z s :=
  le_csSup (cap_bound Z s) (Set.mem_insert _ _)

lemma le_cap (Z : Law G) (h : Supported X s) : Z.cost X ≤ cap Z s :=
  le_csSup (cap_bound Z s) (Set.mem_insert_of_mem _ ⟨X,h,rfl⟩)

def Additive (C : ℕ → G → Prop) :=
  (∀ n, C n 0) ∧ (∀ {r s}, r ≤ s → ∀ x, C r x → C s x) ∧
  ∀ {r s x y}, C r x → C s y → C (r+s) (x+y)

variable {C : ℕ → G → Prop}

lemma power_support (hC : Additive C) (hs : Supported Z (C n)) (m : ℕ) :
    Supported (convPow Z m) (C (m*n)) := by
  induction m with
  | zero => exact support_zero (hC.1 _)
  | succ m ih =>
    rw [Nat.succ_mul,convPow_succ]
    exact support_conv ih hs (fun _ _ => hC.2.2)

theorem greedy (Z : Law G) (hC : Additive C) (r B : ℕ) (he : 0 < ε)
    (h : ∀ X, Supported X (C (B*r)) → X.H < (B:ℝ)*ε) :
    ∃ X, Supported X (C (B*r)) ∧ cap (Z.conv X) (C r) ≤ ε := by
  by_contra! hfail
  have raise (m : ℕ) (hm : m ≤ B) :
      ∃ X, Supported X (C (m*r)) ∧ (m:ℝ)*ε ≤ Z.cost X := by
    induction m with
    | zero => exact ⟨_,support_zero (hC.1 _),by simpa using Z.cost_nonneg (Law.pure 0)⟩
    | succ m ih =>
      obtain ⟨X,hX,hstep⟩ := ih (by omega)
      have hinc : ∃ Y, Supported Y (C r) ∧ ε < (Z.conv X).cost Y := by
        by_contra! he'
        exact (hfail X (fun x hx => hC.2.1 (Nat.mul_le_mul_right r (by omega : m ≤ B))
          x (hX x hx))).not_ge (cap_le he.le he')
      obtain ⟨Y,hY,hi⟩ := hinc
      rw [Nat.succ_mul]
      refine ⟨X.conv Y,support_conv hX hY (fun _ _ => hC.2.2),?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      unfold Law.cost at hstep hi ⊢
      rw [← Law.conv_assoc]
      linarith
  obtain ⟨X,hX,hm⟩ := raise B le_rfl
  exact (h X hX).not_ge (hm.trans (cost_bound Z X))

#print axioms greedy
end Mask
end Cyclic.Orders.NearFour
end
