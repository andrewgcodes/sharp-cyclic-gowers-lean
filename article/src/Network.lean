import NetworkBounds

/-! # Three-list propagation (Section 7.2)

The rational-box form used in the proof of the inverse theorem. The columns may
have arbitrary dependencies. Every retained generator is an original column.
No common denominator is required across different output terms. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

variable {A : Finset V} {R : Rel H d} {U : H → Fin d → V} {P : Fin k → V}

def incident (F : H → Prop) (p : H × H) := F p.1 ∨ F p.2 ∨ F (p.1+p.2)

lemma incident_bound (F : H → Prop) : num (incident F) ≤ 3 * (num F * size H) := by
  have eq : num (fun p : H × H => F p.1 ∧ True) = num F * size H := by
    rw [num_prod F (fun _ => True)]
    simp [num,size]
  have h₁ : num (fun p : H × H => F p.1) ≤ num F * size H :=
    (num_mono (fun _ h => ⟨h,trivial⟩)).trans_eq eq
  have h₂ : num (fun p : H × H => F p.2) ≤ num F * size H := by
    rw [← eq]
    exact num_inj Prod.swap (fun _ h => ⟨h,trivial⟩) (fun _ _ _ _ e => Prod.swap_injective e)
  have h₃ : num (fun p : H × H => F (p.1+p.2)) ≤ num F * size H := by
    rw [← eq]
    apply num_inj (fun p => (p.1+p.2,p.2)) (fun _ h => ⟨h,trivial⟩)
    rintro ⟨x,y⟩ ⟨x',y'⟩ _ _ e
    obtain ⟨e,rfl⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel e) rfl
  unfold incident
  exact (num_union _ _).trans ((add_le_add h₁
    ((num_union _ _).trans (add_le_add h₂ h₃))).trans_eq (by ring))

omit [Fintype H] in
lemma three_occ {x y : H} {u v w : Vec d} (hr : R x y u v w) :
    u ∈ occ R x ∧ v ∈ occ R y ∧ w ∈ occ R (x+y) := by
  refine ⟨⟨x+y,w,v,Or.inr (Or.inl ?_)⟩,
    ⟨x+y,w,u,Or.inr (Or.inr ?_)⟩,⟨x,u,v,Or.inl ?_⟩⟩
  · rw [add_sub_cancel_left]
    exact hr
  · rw [add_sub_cancel_right]
    exact hr
  · rw [add_sub_cancel_left]
    exact hr

theorem cover (hn : 2 ≤ n) (hd : d ≤ n) (ha : A.card ≤ 2^n)
    (hr : Robust n R) (h : Valid (2^n) U A R) :
    ∃ (k : ℕ) (P : Fin k → V) (F : H → Prop), k ≤ n^42 ∧
      (∀ i, ∃ x j, P i = U x j) ∧ num F ≤ size H / 100 ∧
      ∀ z, ¬ F z → ∀ c ∈ occ R z, Box (2^(n^42)) P (ev (U z) c) := by
  let D := fun v z => ∃ c ∈ occ R z, ev (U z) c = v
  obtain ⟨a,F,hF,ha'⟩ := hit A ha D
  have h₀ : ({0} : Finset H).card ≤ width n := by
    rw [card_singleton]
    exact width_pos hn
  obtain ⟨K,hK,hL⟩ := propagate hn hd hr h a univ {0} h₀
  rw [card_univ,Fintype.card_fin] at hK hL
  obtain ⟨k,P,hk,hP,hkeep⟩ := concat U K n
  refine ⟨k,P,F,?_,hP,hF,?_⟩
  · rw [hk]
    exact (Nat.mul_le_mul_right _ hK).trans (length_bound hn hd)
  · intro z hz c hc
    obtain ⟨s,hs,b,hb,he⟩ := ha' z hz _ (occ_valid h hc).2 ⟨c,hc,rfl⟩
    obtain ⟨l,hl,hl',hw⟩ := hL P hkeep s hs
    have hw' := hw 0 (mem_singleton_self _)
    rw [add_zero] at hw'
    obtain ⟨g,hg,hg'⟩ := (hw' b hb).mono (cost_bound hn)
    exact ⟨l,g,hl,hl'.trans (cost_bound hn),hg,he ▸ hg'⟩

/-- A uniform explicit exponent for the rational network lemma. -/
theorem network_explicit (hn : 2 ≤ n) (hd : d ≤ n) (U : H → Fin d → V)
    (A : Finset V) (ha : A.card ≤ 2^n) (R : Rel H d) (h : Valid (2^n) U A R) :
    ∃ (k : ℕ) (P : Fin k → V) (E : H × H → Prop), k ≤ n^42 ∧
      (∀ i, ∃ x j, P i = U x j) ∧ num E ≤ size H ^ 2 / 20 ∧
      ∀ x y, ¬ E (x,y) → ∀ u v w, R x y u v w →
        Box (2^(n^42)) P (ev (U x) u) ∧ Box (2^(n^42)) P (ev (U y) v) ∧
        Box (2^(n^42)) P (ev (U (x+y)) w) := by
  obtain ⟨E,hE,hr⟩ := prune R hn hd
  obtain ⟨k,P,F,hk,hP,hF,hc⟩ := cover hn hd ha hr (h.trim E)
  refine ⟨k,P,fun p => E p ∨ incident F p,hk,hP,?_,?_⟩
  · apply (num_union _ _).trans
    have hi := incident_bound F
    have hf := mul_le_mul_of_nonneg_right hF (size_nonneg H)
    linarith [sq_nonneg (size H)]
  · intro x y hxy u v w r
    have hr' : trim R E x y u v w := ⟨fun he => hxy (Or.inl he),r⟩
    obtain ⟨hu,hv,hw⟩ := three_occ hr'
    have hi : ¬ (F x ∨ F y ∨ F (x+y)) := fun he => hxy (Or.inr he)
    exact ⟨hc x (fun e => hi (Or.inl e)) u hu,
      hc y (fun e => hi (Or.inr (Or.inl e))) v hv,
      hc (x+y) (fun e => hi (Or.inr (Or.inr e))) w hw⟩

/-- The network lemma, with an absolute exponent independent of all inputs.
In fact the argument uses only the additive group structure of the target. -/
theorem network : ∃ C : ℕ, ∀ {H V : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℚ V] {n d : ℕ}, 2 ≤ n → d ≤ n →
    ∀ (U : H → Fin d → V) (A : Finset V), A.card ≤ 2^n →
    ∀ R : H → H → Vec d → Vec d → Vec d → Prop,
    (∀ x y u v w, R x y u v w →
      Small (2^n) u ∧ Small (2^n) v ∧ Small (2^n) w ∧
      ev (U x) u ∈ A ∧ ev (U y) v ∈ A ∧ ev (U (x+y)) w ∈ A ∧
      ev (U x) u + ev (U y) v + ev (U (x+y)) w = 0) →
    ∃ (k : ℕ) (P : Fin k → V) (E : H × H → Prop), k ≤ n^C ∧
      (∀ i, ∃ x j, P i = U x j) ∧ num E ≤ size H ^ 2 / 20 ∧
      ∀ x y, ¬ E (x,y) → ∀ u v w, R x y u v w →
        Box (2^(n^C)) P (ev (U x) u) ∧ Box (2^(n^C)) P (ev (U y) v) ∧
        Box (2^(n^C)) P (ev (U (x+y)) w) := by
  refine ⟨42,?_⟩
  intro H V _ _ _ _ n d hn hd U A ha R h
  exact network_explicit hn hd U A ha R h

#print axioms cover
#print axioms network_explicit
#print axioms network

end Cyclic.Network
end
