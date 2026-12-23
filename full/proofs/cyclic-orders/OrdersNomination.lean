import OrdersNominationAlphabet

/-! First choose one witness for each measured value, allowing
either orientation. The same clock is then tested on the whole
finite alphabet at this label. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Seed Covers budget)
variable {X V W : Type} [Zero V] [Zero W] {p n a b m : ℕ} [Fact (Nat.Prime p)]

abbrev Draw (p n a b m : ℕ) :=
  Seed p (2^(n*(budget a b*m))) (2*(budget a b*m))

theorem nominate (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 2^(n*(budget a b*m)) < p)
    (A : Finset V) (hA : A.card ≤ 2^(n*(a*m)-4)) (ha : 4 ≤ n*(a*m))
    (E : V → Prop) (he : ∀ v, E v → v ∈ A)
    (P : Draw p n a b m → V → W → Prop) (hz : ∀ σ, E 0 → P σ 0 0)
    (h : ∀ v, E v → v ≠ 0 → ∃ T : ZMod p → Prop, eps (n*(b*m)) ≤ pr T ∧
      ∀ σ : Draw p n a b m, Covers T (2^n) σ → ∃ w, P σ v w) :
    ∃ C : Draw p n a b m → V → W, (∀ σ, C σ 0 = 0) ∧
      pr (fun σ => ¬ ∀ v, E v → P σ v (C σ v)) ≤ 1/16 := by
  let I := A.filter (fun v => E v ∧ v ≠ 0)
  have H (i : I) := h i.val (mem_filter.mp i.property).2.1 (mem_filter.mp i.property).2.2
  choose T hT hP using H
  have hc : Counting.size (↥I) * eps (n*(a*m)) ≤ 1/16 := by
    have hi : I.card ≤ 2^(n*(a*m)-4) := (card_filter_le _ _).trans hA
    have hj := Nat.mul_le_mul_right 16 hi
    rw [show (16:ℕ) = 2^4 by decide,← pow_add,Nat.sub_add_cancel ha] at hj
    rw [Counting.size,Fintype.card_coe,eps,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    rw [one_mul]
    exact_mod_cast hj
  have hb := (Dilation.menu hn hm hp T hT).trans hc
  let C := fun σ v => if hpick : v ≠ 0 ∧ ∃ w, P σ v w then
      Classical.choose hpick.2 else 0
  refine ⟨C,by intro σ; simp [C],?_⟩
  apply le_trans _ hb
  apply Cube.pr_mono
  intro σ hσ
  by_contra hbad
  apply hσ
  intro v hv
  by_cases hv' : v = 0
  · subst v
    simpa [C] using hz σ hv
  let i : I := ⟨v,mem_filter.mpr ⟨he v hv,hv,hv'⟩⟩
  have hg : Covers (T i) (2^n) σ := of_not_not (fun h' => hbad ⟨i,h'⟩)
  have H' : ∃ w, P σ v w := hP i σ hg
  rw [show C σ v = Classical.choose H' by simp [C,hv',H']]
  exact Classical.choose_spec H'

#print axioms nominate
end Cyclic.Orders.Joint.Menu
end
