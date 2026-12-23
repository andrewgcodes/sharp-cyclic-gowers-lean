import GowersSelect

/-! Selecting against successively smoothed tests without commuting operators. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {K : ℝ} {C n : ℕ} {D : DistFn p (d+1) → Prop}


def chain (P : Fin k → Panel p k) (τ : ℝ) (l : List (Fin k)) (F : X p k → ℝ) :=
  l.foldr (fun i => op (P i).W τ i) F

theorem chain_unit (P : Fin k → Panel p k) (hτ : 0 < τ) (l : List (Fin k))
    {F : X p k → ℝ} (hF : unit F) : unit (chain P τ l F) := by
  induction l with
  | nil => exact hF
  | cons i l ih => exact op_unit (P i).W hτ i ih

theorem Setup.endpoints (h : Setup p d D K C J L)
    {f : ZMod p → ℝ} (hf : unit f) (i j : Fin (d+1))
    (T : (X p (d+1) → ℝ) → (X p (d+1) → ℝ))
    (ht : ∀ F, unit F → unit (T F)) (hs : ∀ F G, ip F (T G) = ip G (T F))
    (hm : rate K (middleExp C) ≤ ip (S f) (T (S f))) :
    ∃ (U : X p d → Prop) (ξ : X p d → ZMod p) (A B : Panel p (d+1)) (G : X p (d+1) → ℝ),
      Panel.Good D J L A ∧ Panel.Good D J L B ∧ unit G ∧
      rate K (pairExp C) - 2*rate K (errorExp C) ≤
      ip (selected i f U ξ)
        (op A.W (regularizer K C J) i (T (op B.W (regularizer K C J) j G))) := by
  obtain ⟨U,ξ,A,hA,ha,hea⟩ := h.select i hf (ht _ (S_unit hf)) (exp_order C).2.1 hm
  let F := selected i f U ξ
  have hF : unit F := selected_unit _ hf _ _
  rw [hs] at ha
  obtain ⟨V,ζ,B,hB,hb,heb⟩ := h.select j hf (ht F hF) (le_refl (lastExp C)) ha
  let G := selected j f V ζ
  have hG : unit G := selected_unit _ hf _ _
  refine ⟨U,ξ,A,B,G,hA,hB,hG,?_⟩
  let Y := op B.W (regularizer K C J) j G
  have hY : unit Y := op_unit _ h.tau _ hG
  have hγ := (rate_pos h.base (errorExp C)).le
  have h1 : ip (T F) G - rate K (errorExp C) ≤ ip (T F) Y := ip_error (ht _ hF) heb hγ
  have h2 : ip (T Y) F - rate K (errorExp C) ≤
      ip (T Y) (op A.W (regularizer K C J) i F) := ip_error (ht _ hY) hea hγ
  rw [ip_comm, ip_comm (T F), hs Y F] at h1
  rw [ip_comm, op_symmetric] at h2
  change rate K (pairExp C) ≤ ip G (T F) at hb
  change _ ≤ ip F (op A.W (regularizer K C J) i (T Y))
  linarith only [hb,h1,h2]

def Positive (D : DistFn p (d+1) → Prop) (K : ℝ) (C : ℕ) (J L : ℝ)
    (f : ZMod p → ℝ) : Prop :=
  ∃ (U : X p d → Prop) (ξ : X p d → ZMod p) (P : Fin (d+1) → Panel p (d+1))
    (G : X p (d+1) → ℝ), (∀ i, Panel.Good D J L (P i)) ∧ unit G ∧
      rate K (pairExp C) - 2 * rate K (errorExp C) ≤
        ip (selected 0 f U ξ) (chain P (regularizer K C J) (List.finRange (d+1)) G)

theorem Setup.positive (h : Setup p d D K C J L) {f : ZMod p → ℝ} (hf : unit f)
    (hs : rate K 1 ≤ energy (S (d := d+1) f)) : Positive D K C J L f := by
  have hd : d = 1 ∨ d = 2 := by have := h.low; have := h.high; omega
  rcases hd with hd|hd <;> subst d
  · obtain ⟨U,ξ,A,B,G,hA,hB,hG,hc⟩ := h.endpoints hf 0 1 id (fun _ he => he)
      ip_comm ((rate_mono h.base (exp_order C).1).trans (hs.trans_eq (ip_self _).symm))
    refine ⟨U,ξ,![A,B],G,?_,hG,?_⟩
    · intro i
      fin_cases i
      · exact hA
      · exact hB
    · exact hc
  · obtain ⟨M,hM,hm⟩ := h.middle 1 hf hs
    obtain ⟨U,ξ,A,B,G,hA,hB,hG,hc⟩ := h.endpoints hf 0 2
      (op M.W (regularizer K C J) 1) (fun _ he => op_unit _ h.tau _ he)
      (op_symmetric M.W 1) hm
    refine ⟨U,ξ,![A,M,B],G,?_,hG,?_⟩
    · intro i
      fin_cases i
      · exact hA
      · exact hM
      · exact hB
    · exact hc

#print axioms Setup.positive
end Cyclic.Gowers.Glue
