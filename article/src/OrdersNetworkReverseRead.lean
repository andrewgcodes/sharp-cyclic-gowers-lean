import OrdersNetworkReverseMark
import OrdersDescentNPDiagonal
import OrdersCoordTrunc
import ShortLiftScalar

/-! Evaluate a captured label on its own argument. The finite set of
residual candidates is used as an alphabet, never as a partition on
which a single atom must be chosen. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}
namespace Recovery
variable {A S : H → Prop} {q : H → ℝ}

variable {N : H → ℝ} {T : H → H → ℝ}

lemma choice_np (h : Choice j L T) (x : H) : NP j L (T x) := by
  obtain ⟨_,_,hF,hm⟩ := h
  exact hF _ (hm x)

lemma plus_cost (hL : 2 ≤ L) : L + L^3 ≤ L^4 := by
  rw [show 4 = 3+1 from rfl,pow_succ L 3]
  apply le_trans _ (Nat.mul_le_mul_left (L^3) hL)
  rw [Nat.mul_two]
  exact Nat.add_le_add_right (Nat.le_self_pow (by decide) _) _

variable [Fintype H]

omit [AddCommGroup H] in
lemma count_of {V : Type} [AddCommGroup V] (A : H → Prop) (T : H → V)
    (S : Finset V) (hS : S.card ≤ 2^L) (hT : ∀ x, T x ∈ S) : symbols A T ≤ 2^L :=
  (card_le_card (image_subset_iff.mpr fun x _ => hT x)).trans hS

lemma count (A : H → Prop) (h : Choice j L T) : symbols A T ≤ 2^L := by
  obtain ⟨S,hS,_,hT⟩ := h
  exact count_of A T S hS hT

lemma count_zero (A : H → Prop) (h : Choice 0 L T) :
    symbols A (fun x => T x x) ≤ 2^L := by
  obtain ⟨S,hS,hF,hT⟩ := h
  refine le_trans (b:=(S.image (fun f => f 0)).card) (card_le_card ?_) (card_image_le.trans hS)
  apply image_subset_iff.mpr
  intro x _
  exact mem_image.mpr ⟨T x,hT x,((hF _ (hT x)).zero_const x).symm⟩

lemma reduce_positive (hk : j+2 ≤ k) (hj : 1 ≤ j) (hL : 2 ≤ L)
    (hN : NP (k-1) L N) (hT : Choice j L T) (he : ∀ x, S x → q x = N x + T x x)
    (hp : eps n ≤ Cube.pr S) {P : Fin d → H → ℝ} (hd : d ≤ L)
    (hP : ∀ i, NP j L (P i))
    (hc : ∀ x, S x → Thick (npBalls H (j-1) L) L (IBox L P) (T x)) :
    Reduced k j (L^4) S q := by
  obtain ⟨R,hsize,_,hT⟩ := hT
  let D := R.filter (Thick (npBalls H (j-1) L) L (IBox L P))
  have hD (f) (hf : f ∈ D) : Thick (npBalls H (j-1) L) L (IBox L P) f :=
    (mem_filter.mp hf).2
  have hsize' : D.card ≤ 2^L := (card_filter_le _ _).trans hsize
  obtain ⟨g,hg,U,hu,hu',hdiag⟩ := npBalls_diagonal_pow hL hd le_rfl hP hsize' hD T
  have hm (x) (hx : S x) : T x ∈ D := mem_filter.mpr ⟨hT x,hc x hx⟩
  obtain ⟨b,hb⟩ := Cube.pr_exists ((eps_pos _).trans_le hp)
  obtain ⟨u,hu₀,_⟩ := hdiag b (hm b hb)
  have hall (x : H) : ∃ f ∈ U, S x → T x x = g x + f x := by
    by_cases hx : S x
    · obtain ⟨v,hv,hve⟩ := hdiag x (hm x hx)
      exact ⟨v,hv,fun _ => hve⟩
    exact ⟨u,hu₀,fun h => (hx h).elim⟩
  choose F hF hf using hall
  refine ⟨fun hz => by omega,fun _ => ⟨_,F,(hN.add (hg.degree (by omega))).mono
    (plus_cost hL),⟨U,hu,fun v hv => (hu' _ hv).mono (Nat.pow_le_pow_right
      (by omega) (by decide)),hF⟩,?_⟩⟩
  intro x hx
  rw [he x hx,hf x hx,add_assoc]

omit [Fintype H] in
lemma reduce_zero (hk : 2 ≤ k) (hL : 2 ≤ L) (hN : NP (k-1) L N)
    (he : ∀ x, S x → q x = N x + T x x) {P : Fin d → ℝ} (hd : d ≤ L)
    (hc : ∀ x, S x → IBox L P (T x x)) : Reduced k 0 (L^4) S q := by
  obtain ⟨g,hg,hfg⟩ := NP.diagonal_IBox (by omega : 1 ≤ L) (f:=fun x => T x x) hc
  have hg' : NP (k-1) (L^3) g := (hg.degree (by omega)).mono
    ((Nat.mul_le_mul_right L hd).trans ((sq L).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (by decide))))
  refine ⟨fun _ => ⟨_,(hN.add hg').mono (plus_cost hL),?_⟩,fun hj => by omega⟩
  intro x hx
  rw [he x hx,hfg x hx]

#print axioms reduce_positive
#print axioms reduce_zero
end Recovery
end Cyclic.Orders.Agreement
end
