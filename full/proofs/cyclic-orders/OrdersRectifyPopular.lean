import OrdersRectifyMargin
import OrdersCatalogueHits

/-! Large probability in one finite box forces smallness on
every short displacement after taking some allowed multiple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
open Catalogue (rate)
variable {I : Type} [Fintype I] {H N : I → ℕ} {B : ℕ}

theorem step {u : I → ℤ} (hu : Within N u)
    (hN : ∀ i, 2*(B+1)*Fintype.card I*(B*N i) ≤ H i)
    (P : (I → ℤ) → Prop) (h : 3*rate B ≤ pr (fun z : Sample H => P (base z))) :
    ∃ (a : I → ℤ) (j : ℕ), 1 ≤ j ∧ j ≤ B ∧ P (a+j • u) ∧ P a := by
  let f := fun i : Fin (B+1) => i.val • u
  have lower (i : Fin (B+1)) :
      2*rate B ≤ pr (fun z : Sample H => P (base z+f i)) := by
    have hh : Within (fun k => B*N k) (-f i) := by
      intro k
      change (-(i.val • u k)).natAbs ≤ B*N k
      rw [nsmul_eq_mul,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_lt_succ i.isLt) (hu k)
    have e := translated H (fun k => B*N k) B hN hh (fun t => P (t+f i))
    have he (x : I → ℤ) : -f i+x+f i = x := by abel
    simp only [he] at e
    change pr (fun z : Sample H => P (base z)) ≤ _ + rate B at e
    linarith only [e,h]
  have high := Cube.pr_fubini (fun i (z : Sample H) => P (base z+f i)) lower
  have hits : ∃ z : Sample H, Catalogue.hits P f (base z) := by
    by_contra! h'
    rw [Cube.pr_pair_rev (fun i (z : Sample H) => P (base z+f i))] at high
    have he : 2*rate B ≤ rate B :=
      high.trans (Law.avg_of_le _ (fun z _ => Catalogue.sparse (h' z)))
    have hr : 0 < rate B := by unfold rate;positivity
    linarith
  obtain ⟨z,i,j,hij,hi,hj⟩ := hits
  refine ⟨base z+f i,j.val-i.val,Nat.sub_pos_of_lt hij,by omega,?_,hi⟩
  have he : i.val ≤ j.val := hij.le
  change P (base z+i.val • u+(j.val-i.val) • u)
  rwa [add_assoc,← add_smul,Nat.add_sub_of_le he]

omit [NormedSpace ℝ E] in
theorem local_multiple (hN : ∀ i, 2*(B+1)*Fintype.card I*(B*N i) ≤ H i)
    (A : (I → ℤ) →+ G) (b : G)
    (h : 3*rate B ≤ pr (fun z : Sample H => Admissible π M R (A (base z)-b))) :
    ∀ x, Within N x → Admissible π ((M*M)*B) (M*R+M*R) (A x) := by
  intro x hx
  obtain ⟨u,j,hj,hB,h₁,h₂⟩ := step hx hN (fun t => Admissible π M R (A t-b)) h
  obtain ⟨m,hm,hM,he⟩ := h₁.sub h₂
  rw [map_add,map_nsmul,sub_sub_sub_cancel_right,add_sub_cancel_left] at he
  exact ⟨m*j,Nat.mul_pos hm hj,Nat.mul_le_mul hM hB,by rwa [mul_smul]⟩

#print axioms local_multiple
end Cyclic.Orders.Joint.Rectify
end
