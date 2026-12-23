import OrdersNoiseTestCodes

/-! A single good set accepts every tested point in the
intersection for at least 99 percent of all tuples. The bound
on the number of noise letters does not enter the parameters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}


structure Tuning (d e m n B M T R : ℕ) (L J : ℝ) : Prop where
  steps : 1 ≤ B
  width : B*(B*(B*T)) ≤ 2^R
  large : ((R:ℝ)+2)*(d+e)+slack < (B:ℝ)*slack
  rate : 2 ≤ L
  size : B^(2*m)*(M*n) ≤ T
  small : (((R:ℝ)+2)*d+slack)/L^m + 6*slack ≤ 1/100000
  paid : ((R:ℝ)+2)*e+slack + L*(((R:ℝ)+2)*d+slack) ≤ J

abbrev Alphabet (q r B T s : ℕ) :=
  Code q r (radius q (B*(B*(B*T)))) (radius r (B*(B*(B*T))*s))

lemma enter {P : Fin d → G} {W : Fin e → G} {Y : Fin q → G}
    {U : Fin q → Vec r} {x : G} (hn : 1 ≤ n)
    (hU : ∀ i, ‖U i‖ ≤ s) (h : placed P W Y n x) :
    expand P (expand W (reachable Y U s)) n x := by
  obtain ⟨i,y,z,hy,hz,he⟩ := h
  refine ⟨y,z+Y i,hy,⟨z,Y i,hz,?_,rfl⟩,by rw [← add_assoc,he,sub_add_cancel]⟩
  refine (reachable_add Y U s).2.1 hn _ ⟨Pi.single i 1,?_,?_,?_⟩
  · intro j
    simp [Pi.single_apply]
    split <;> simp
  · intro j
    rw [show ev U (Pi.single i 1) = U i by simp [ev,Pi.single_apply]]
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (U i) j).trans (hU i)
  simp [ev,Pi.single_apply]

variable [Fintype I] [Nonempty I] [Fintype G]

theorem finite (h : Tuning d e m n B M T R L J) (hn : 1 ≤ n)
    (P : I → Fin d → G) (W : Fin e → G) (Y : Fin q → G)
    (U : Fin q → Vec r) (hU : ∀ i, ‖U i‖ ≤ s) (A : Fin r → G) (X : α → G) :
    ∃ S, accepted m n P W Y X S ∧
      rich B M J (draw Y U A : Alphabet q r B T s → G) X S := by
  let C (i : I) := expand (P i) (expand W (reachable Y U s))
  have ha (i : I) : Mask.Additive (C i) := additive _ (additive _ (reachable_add Y U s))
  obtain ⟨Z,hZ,hH,hp⟩ := conclude P W h.steps h.width h.large slack_pos
    (reachable_add Y U s) _ (low Y U A _ s) h.rate h.size h.small h.paid
  let S (u : α) := ∃ a : Fin (m+1) → I,
    cap Z (common C a (M*n)) ≤ 1/1000 ∧ common C a n (X u)
  refine ⟨S,hp.trans (Cube.pr_mono ?_),tested _ X S hZ hH ?_⟩
  · intro a hcap u hu
    exact ⟨a,hcap,fun j => enter hn hU (hu j)⟩
  intro l _ hl u hu
  obtain ⟨a,hc,hx⟩ := hu
  have hadd := common_add ha a
  exact segment_price hadd hx ((cap_mono Z (hadd.2.1 (Nat.mul_le_mul_right _ hl))).trans hc)

#print axioms enter
#print axioms finite

end Cyclic.Orders.Joint.Smoothed
end
