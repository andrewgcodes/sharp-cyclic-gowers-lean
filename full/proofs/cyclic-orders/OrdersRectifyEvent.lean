import OrdersRectifyGcd

/-! If a multiplier detects a nonzero combination of modes it
detects the underlying defect at most base points. This suffices
to bound the order of the whole combination. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (weight log_superset weight_nn avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I X G : Type} [Fintype I] [Nonempty I] [AddCommGroup G] {D Q : ℕ}

theorem event (q : I → G) (hq : ∀ i, TorsionAt Q (q i))
    (x : G) (h : ∀ t : ℕ, t • x ≠ 0 → 1/2 ≤ pr (fun i => t • q i ≠ 0)) :
    TorsionAt (Q^2) x := by
  have h₀ : Q.factorial • x = 0 := by
    have he (i : I) : Q.factorial • q i = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (Nat.dvd_factorial (order_le q hq i).1 (order_le q hq i).2)
    by_contra hx
    have hh := h _ hx
    simp [he,pr,Law.probability] at hh
    norm_num at hh
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₀
  have hp := Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos _)
  refine ⟨addOrderOf x,hp,?_,addOrderOf_nsmul_eq_zero _⟩
  refine charge _ (order_le q hq) hp.ne' 2 (by decide) ?_
  intro t ht
  simp only [addOrderOf_dvd_iff_nsmul_eq_zero] at ht ⊢
  simpa only [Nat.cast_ofNat] using h t ht

theorem combination (q : I → G) (hq : ∀ i, TorsionAt Q (q i))
    (T : Finset ℕ) (b : ℕ → G) (c : ℕ → ℤ)
    (h : ∀ m ∈ T, pr (fun i => b m ≠ m • q i) ≤ 1/20) :
    TorsionAt (Q^2) (∑ m ∈ T, c m • b m) := by
  apply event q hq
  intro t ht
  obtain ⟨m,hm,hb⟩ : ∃ m ∈ T, t • b m ≠ 0 := by
    by_contra! h'
    apply ht
    rw [smul_sum]
    exact sum_eq_zero fun m hm => by rw [smul_comm,h' m hm,smul_zero]
  have he : pr (fun i => t • q i = 0) ≤ 1/20 := by
    refine (Cube.pr_mono ?_).trans (h m hm)
    intro i hi he
    exact hb (by rw [he,smul_comm,hi,smul_zero])
  rw [show (fun i => t • q i ≠ 0) = (fun i => ¬ (t • q i = 0)) from rfl,Cube.pr_not]
  linarith

#print axioms combination
end Cyclic.Orders.Joint.Rectify
end
