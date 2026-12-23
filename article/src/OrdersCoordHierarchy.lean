import OrdersCoordCoherent
import OrdersCoordLowerList
import CoordLift

/-! Differences of a selected nil-polynomial use a fixed list of
lower nil-polynomials. The binomial coefficients of the readout
are absorbed into the list before choosing any cube. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Nil Nil.Bin Finset
open scoped Classical
set_option autoImplicit false

namespace Hierarchy
variable {k e d : ℕ} {G : Model d} {F : Vec d → ℝ}

lemma cancel {u : Word k → Vec d} (hu : G.Cube u) (hF : Form G e F) (hk : e < k) :
    alt (fun w => F (u w)) = 0 := by
  have h : BoolPoly e (fun w => F (u w)) := by
    clear hk
    induction hF with
    | const r => exact Coord.BoolPoly.const r
    | add _ _ ih ig => exact ih.add ig
    | var i _ ih => exact (hu.boolPoly i).mul ih
    | mono ht _ ih => exact ih.weak ht
  have hz := h.alternating hk
  simp only [pow_add,mul_assoc,← mul_sum] at hz
  simp only [alt,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

lemma full_change {α : Index G → ℝ} (hα : Represents G F α) {x y : Vec d}
    (z : Index G → Index G → ℤ)
    (hz : ∀ b, mon b.val y - mon b.val x = ∑ a, (z b a : ℝ) * Carry.lower G a x) :
    F y - F x = ∑ i : Index G × Index G,
      (z i.1 i.2 : ℝ) * (α i.1 * Carry.lower G i.2 x) := by
  rw [hα,hα,← sum_sub_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [← mul_sub,hz b,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma alt_error {r N : ℕ} {f u : Word k → ℝ} (hu : alt u = 0)
    (A : Fin r → Word k → ℝ) (z : Word k → Fin r → ℤ)
    (hb : ∀ w i, |z w i| ≤ (2:ℤ)^N)
    (he : ∀ w, u w - f w = ∑ i, (z w i:ℝ) * A i w) :
    ∃ t : Word k → Fin r → ℤ, (∀ w i, |t w i| ≤ (2:ℤ)^N) ∧
      alt f = ∑ w, ∑ i, (t w i:ℝ) * A i w := by
  refine ⟨fun w i => -((-1)^w.card * z w i),?_,?_⟩
  · intro w i
    simpa only [abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul] using hb w i
  rw [← sub_zero (alt f),← hu,alt,alt,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [← smul_sub,← neg_sub,he w,zsmul_eq_mul,mul_neg,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_neg,Int.cast_mul,neg_mul,mul_assoc]

end Hierarchy

theorem NP.hierarchy (e k : ℕ) (_he : 1 ≤ e) (hek : e < k) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {H : Type} [AddCommGroup H] {L : ℕ}, 2 ≤ L → ∀ {f : H → ℝ}, NP e L f →
      ∃ r ≤ L^C, ∃ F : Fin r → H → ℝ, (∀ i, NP (e-1) (L^C) (F i)) ∧
        ∀ p : Params k H, ∃ z : Word k → Fin r → ℤ, (∀ w i, |z w i| ≤ (2:ℤ)^(L^C)) ∧
          alt (fun w => f (slot w p)) = ∑ w, ∑ i, (z w i : ℝ) * F i (slot w p) := by
  obtain ⟨a,ha,hcube⟩ := Model.coherent_bound e k
  obtain ⟨b,hb,hlist⟩ := Carry.list_cost e
  refine ⟨a*b,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro H inst L hL f hf
  obtain ⟨d,hd,G,hs,hc,g,hg,hg',F,hF,he⟩ := hf
  obtain ⟨α,hα,_⟩ := expansion hF hs.ge
  have hM : L ≤ L^a := Nat.le_self_pow (by omega) _
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hM
  obtain ⟨_,hr,hsmall,hz⟩ := hlist (hL.trans hM) (hd.trans hM) G hs (hc.mono hpow) g hg
    (fun x => (hg' x).trans hpow)
  let ι := Index G × Index G
  let E := (Fintype.equivFin ι).symm
  let A := fun (i : Fin (Fintype.card ι)) x => α (E i).1 * Carry.lower G (E i).2 (g x)
  rw [pow_mul]
  refine ⟨_,by simpa only [ι,Fintype.card_prod,pow_two] using hr,A,
    fun i => hsmall (E i).2 (α (E i).1),?_⟩
  intro p
  obtain ⟨u,hu,_,hmod,_,hcorr⟩ := hcube hL G hs hc (hg k p.2 p.1) (fun w => hg' _)
  let x := fun w => g (slot w p)
  let γ := fun w => G.mul (G.inv (x w)) (u w)
  have hcoeff (w) (j : Index G) := hz j (x w) (γ w) (hmod w).symm (hcorr w) 1
    (by simp) (fun _ => rfl)
  choose z hsize heq using hcoeff
  let t := fun w (i : Fin (Fintype.card ι)) => z w (E i).1 (E i).2
  refine Hierarchy.alt_error (Hierarchy.cancel hu hF hek) (fun i w => A i (slot w p))
    t (fun w i => hsize w _ _) ?_
  intro w
  have hw (j) := heq w j
  simp only [γ,G.mul_inv_cancel,Int.cast_one,one_mul] at hw
  rw [he]
  exact (Hierarchy.full_change hα (z w) hw).trans
    (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm

#print axioms NP.hierarchy
end Cyclic.Orders.Agreement
