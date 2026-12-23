import OrdersReturnMetricGlue
import OrdersReturnMetricRestore
import OrdersReturnChain
import OrdersCoefficientsInterfaces

/-! Metric transposition. The agreement on the selected pairs is
exact. Each new prefix level adds only one signed alphabet operation.
The cost ball used in the return may be chosen after the anchor. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

variable {U : Type} [AddCommGroup U] [Module ℚ U] {e j : ℕ}

theorem transpose (C : Balls V) (hn : 1 ≤ n) {T : Tab m r H U} (hT : B m r n T)
    (M : H → U →ₗ[ℚ] V) (Ω : Steps m H → H → Prop)
    (G : Tab m (r+1) H V) (hg : ∀ p, Base (r+1) n L (C.near n) (G p))
    (h : eps n ≤ pr (Ordered.Fits T M Ω G))
    (P : Finset V) (hP : ∀ p x z, G p x z ∈ alphabet P 1) :
    ∃ F : Tab m (r+1) H V,
      Table m (r+1) (transCost m*n) (transCost m*n*L) (C.near (transCost m*n)) F ∧
      eps (transCost m*n) ≤ pr (Ordered.Fits T M Ω F) ∧
      ∀ p x z, F p x z ∈ alphabet P (m+1) := by
  induction m generalizing n with
  | zero =>
    rw [transCost,one_mul]
    exact ⟨G,table_zero.mpr ((hg _).mono le_rfl (Nat.le_mul_of_pos_left _ hn)
      (fun _ => id)),h,hP⟩
  | succ m ih =>
    let j := (2*transCost m + 2)*n
    have hj : j = transCost m*(2*n)+2*n := by unfold j; ring
    let S := fun t => eps (2*n) ≤ pr (Ordered.Fits (slice T t) M (slice Ω t) (slice G t))
    have hS : eps j ≤ pr S := by
      unfold Ordered.Fits at h
      rw [← pr_cons_pair] at h
      have hu := prune_both hn h
      apply (eps_le (by omega : 2*n ≤ j)).trans
      unfold S Ordered.Fits slice
      exact hu
    have ha (t) (ht : S t) : ∃ F : Tab m (r+1) H V,
        Table m (r+1) j (j*L) (C.near j) F ∧
        eps j ≤ pr (Ordered.Fits (slice T t) M (slice Ω t) F) ∧
        ∀ p x z, F p x z ∈ alphabet P (m+1) := by
      have hw : n ≤ 2*n := by omega
      obtain ⟨F,hf,hp,hh⟩ := ih (n := 2*n) (by omega) ((hT.slice t).mono hw)
        (slice Ω t) (slice G t) (fun p => (hg (Fin.cons t p)).mono hw le_rfl (fun _ => C.mono hw))
        ht (fun p => hP (Fin.cons t p))
      have h' : transCost m*(2*n) ≤ j := by omega
      exact ⟨F,(table_bounds C m (r+1) L).mono hf h',(eps_le h').trans hp,hh⟩
    choose! F hf hp hh using ha
    rw [transCost,mul_assoc]
    exact join_prefix C (n := j) (by omega) (hT.mono (by omega)) M Ω S F hS hf hp P hh

theorem across (C : Balls V) (hn : 2 ≤ n) {T : Tab m r H U}
    (hT : B m r n T) (hs : ∀ p, ShortX L n (T p))
    (M M' M'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop)
    (h : eps n ≤ pr (fun y : Steps m H × H × H => S y.2.1 ∧
      ∃ g : Row r H (H → V), D r n g ∧
        ∀ z x, C.near n ((M y.2.1 + M' y.2.2 + M'' (u-y.2.1-y.2.2))
          (T y.1 x z) - g z x)))
    (P : Finset V) (hP : ∀ p a x z, S a → M a (T p x z) ∈ P) :
    ∃ G : Tab m (r+1) H V,
      Table m (r+1) (cross m*n) (cross m*n*L) (C.near (cross m*n)) G ∧
      eps (cross m*n) ≤ pr (fun q : Steps m H × H =>
        S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = M q.2 (T q.1 x z)) ∧
      ∀ p x z, G p x z ∈ alphabet P (m+1) := by
  obtain ⟨G,hG,hg,ha⟩ := bottoms C hn hT hs M M' M'' u S h P hP
  rw [cross,mul_assoc (transCost m) 4802 n]
  exact transpose C (by omega : 1 ≤ 4802*n) (hT.mono (by omega)) M (fun _ => S)
    G hG hg P ha

theorem from_eq9 (hn : 2 ≤ n)
    {B : Balls V} {A : Finset V} {F : H → Tab m r H V}
    {W : Fin e → V} {T : Tab m r H (Fin j → ℚ)} {S : H → Prop} {M : H → (Fin j → ℚ) →ₗ[ℚ] V}
    (h9 : Eq9 B A t n L F W T S M)
    (P : Finset V) (hP : ∀ p a x z, S a → M a (T p x z) ∈ P) :
    ∃ G : Tab m (r+1) H V,
      Table m (r+1) (cross m*n) (cross m*n*L) ((combined B t L W).near (cross m*n)) G ∧
      eps (cross m*n) ≤ pr (fun q : Steps m H × H =>
        S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = M q.2 (T q.1 x z)) ∧
      ∀ p x z, G p x z ∈ alphabet P (m+1) := by
  obtain ⟨M',M'',u,h⟩ := h9.mixed
  refine across (combined B t L W) hn h9.code.1 h9.code.2.1 M M' M'' u S ?_ P hP
  apply h.trans (pr_mono ?_)
  rintro y ⟨ha,g,hg,he⟩
  exact ⟨ha,g,hg,fun z x => (combined B t L W).mono (by omega : 1 ≤ n) (to_combined (he z x))⟩

#print axioms transpose
#print axioms across
#print axioms from_eq9
#print axioms restore
end Cyclic.Orders.Return.Metric
end
