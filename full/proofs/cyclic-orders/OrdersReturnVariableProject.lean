import OrdersReturnVariableInput

/-! A single integral projection on a set of weak rows. Every error
is a sum of rational multiples of at most d actual row evaluations. -/
noncomputable section
namespace Cyclic.Orders.Agreement.RowReturn
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j d L n m r a b : ℕ} {H : Type} [AddCommGroup H] {η : ℝ}

variable {e D : ℕ}
open Matrix

lemma abs_iff (z : ℤ) (n : ℕ) : |z| ≤ (2:ℤ)^n ↔ z.natAbs ≤ 2^n := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast Iff.rfl

lemma projection (hn : 2 ≤ n) (hd : d ≤ n)
    (P : Fin d → H → ℝ) (S : Set (R d))
    (hb : ∀ x ∈ S, ∀ i, |x i| ≤ (2:ℤ)^n)
    (hw : ∀ x ∈ S, (npBalls H e L).near D (read P x)) :
    ∃ (q : ℕ) (π : R d →+ R d), 0 < q ∧ q ≤ 2^(n^5) ∧
      (∀ x ∈ S, π x = 0) ∧
      (∀ x, (∀ i, |x i| ≤ (2:ℤ)^n) → ∀ i, |π x i| ≤ (2:ℤ)^(n^7)) ∧
      ∀ x, (npBalls H e L).near (d*D)
        (read P x - read (fun i => (q:ℚ)⁻¹ • P i) (π x)) := by
  let A := fun x : S => x.val
  obtain ⟨p⟩ := Short.exists_pivot (B := 2^n) A
    (fun x i => (abs_iff _ _).mp (hb _ x.property i))
  refine ⟨p.D,p.proj.mulVecLin.toAddMonoidHom,p.D_pos,
    p.D_le.trans (Short.height_le_bound.trans (Short.bound_le hn hd le_rfl)),
    fun x hx => p.proj_kills ⟨x,hx⟩,?_,?_⟩
  · intro x hx i
    exact (abs_iff _ _).mpr ((p.proj_vec_le x (fun j => (abs_iff _ _).mp (hx j)) i).trans
      (Short.Rank.projected_bound hn hd))
  intro x
  have he (v : R d) : read (fun i => (p.D:ℚ)⁻¹ • P i) v =
      (p.D:ℚ)⁻¹ • read P v := by
    change (∑ i, v i • ((p.D:ℚ)⁻¹ • P i)) = (p.D:ℚ)⁻¹ • ∑ i, v i • P i
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  have hs : read P x = Short.Rank.residual p P x +
      (p.D:ℚ)⁻¹ • read P (p.proj *ᵥ x) := Short.Rank.split p P x
  rw [he,hs]
  change (npBalls H e L).near (d*D) (Short.Rank.residual p P x +
    (p.D:ℚ)⁻¹ • read P (p.proj *ᵥ x) - (p.D:ℚ)⁻¹ • read P (p.proj *ᵥ x))
  rw [add_sub_cancel_right]
  have hr := npBalls_combination (F := fun i => read P (A (p.row i)))
    (fun i => hw _ (p.row i).property) (Short.Rank.coefficients p x)
  rw [Fintype.card_fin] at hr
  exact (npBalls H e L).mono (Nat.mul_le_mul_right D p.le) hr

def bits (k L : ℕ) := k + L + 2

omit [AddCommGroup H] in
lemma moment_bound {z : Rows k d H} (hz : ∀ c w i, |z c w i| ≤ (2:ℤ)^L)
    (u : Word k) (c : Params k H) (i : Fin d) :
    |moment z u c i| ≤ (2:ℤ)^(k+L) := by
  rw [moment,Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (2:ℤ)^L) ?_).trans_eq ?_
  · intro w _
    split
    · exact hz _ _ _
    · simp
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,pow_add]
  push_cast
  rfl

omit [AddCommGroup H] in
lemma moment_change (π : R d →+ R d) (z : Rows k d H) (u : Word k) (c : Params k H) :
    moment (fun c w => π (z c w)) u c = π (moment z u c) := by
  simp only [moment,map_sum]
  exact sum_congr rfl fun w _ => by split <;> simp

#print axioms projection
end Cyclic.Orders.Agreement.RowReturn
end
