import OrdersNoiseSumBox

/-! When the entropy increment is small, many integer
coefficients must evaluate to differences of supported noise
samples. The shifts need not come from the same intersection. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
variable {α β ω : Type} [Fintype α] [Fintype β] [Fintype ω]


variable {k M : ℕ} [NeZero M]

omit [NeZero M] in
lemma diff_digits (a b : Fin k → Fin M) (i : Fin k) :
    ((digits a - digits b) i).natAbs < M := by
  simp only [digits,Pi.sub_apply]
  omega

omit [Fintype G] in
lemma value_sub (v : Fin k → G) (a b : Fin k → ℤ) :
    ev v (a-b) = ev v a - ev v b := by
  simp only [ev,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem count_relations (N : Law G) (v : Fin k → G) (D : Finset (Fin k → ℤ)) (h₀ : 0 ∈ D)
    (hd : ∀ w : Fin k → ℤ, (∀ i, (w i).natAbs < M) →
      ∀ g u, 0 < N.mass g → 0 < N.mass u → ev v w = u-g → w ∈ D) :
    k * Real.log M ≤ N.cost (product k (fun i => segment M (v i))) + Real.log D.card := by
  let tag : (Fin k → Fin M) → (Fin k → Fin M) → ↥D := fun a c =>
    if h : digits a - digits c ∈ D then ⟨_,h⟩ else ⟨_,h₀⟩
  have hc (a c : Fin k → Fin M) (g u : G) (hg : 0 < N.mass g) (hu : 0 < N.mass u)
      (he : g + ev v (digits a) = u + ev v (digits c)) :
      (tag a c).val = digits a - digits c := by
    have h : digits a - digits c ∈ D := by
      apply hd _ (diff_digits a c) g u hg hu
      rw [value_sub,sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm (ev v (digits a))] using he
    simp [tag,h]
  have h : Real.log (Fintype.card (Fin k → Fin M)) ≤
      N.cost ((Law.unif _).map (fun a : Fin k → Fin M => ev v (digits a))) +
      Real.log (Fintype.card ↥D) := by
    apply ambiguity N _ tag
    intro a b c g u x hg hu hx ha hb hh
    have he := congrArg Subtype.val hh
    rw [hc _ _ _ _ hg hx ha,hc _ _ _ _ hu hx hb] at he
    have h' := sub_left_inj.mp he
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun h' i))
  rw [box_product,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Nat.cast_pow,Real.log_pow] at h
  exact h

theorem many {η : Law G} {J : ℝ} (hZ : ∃ U, Z = η.conv U)
    (hH : (convPow Z k).H ≤ (convPow η k).H + J)
    (v : Fin k → G) (hv : ∀ i, Z.cost (segment M (v i)) ≤ ε)
    (D : Finset (Fin k → ℤ)) (h₀ : 0 ∈ D)
    (hd : ∀ w : Fin k → ℤ, (∀ i, (w i).natAbs < M) →
      ∀ g u, 0 < (convPow η k).mass g → 0 < (convPow η k).mass u → ev v w = u-g → w ∈ D) :
    k * Real.log M ≤ J + k*ε + Real.log D.card :=
  (count_relations _ v D h₀ hd).trans (add_le_add (payment hZ hH _ hv) le_rfl)

#print axioms count_relations
#print axioms many

end Cyclic.Orders.Joint.Smoothed
end
