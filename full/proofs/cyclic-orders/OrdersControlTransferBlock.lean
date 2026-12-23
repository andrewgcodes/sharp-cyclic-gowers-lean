import OrdersControlTransferChar
import OrdersControlPeriod
import OrdersDescentLift

/-!
# Realizing a complete block by a height-one linear test

The prime map lifts to the integer line. The suspended orbit has the
desired new period before the final embedding, which preserves this
period. No decoder normalization or subsequent dilation is needed.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
open Gowers
open scoped ComplexConjugate
set_option autoImplicit false
variable {s D N p : ℕ} {L L' : ℝ} {T : Source}

def dimension (s D : ℕ) := ((2+(s-1)*D)^(s-1))^2
lemma dimension_pos (s D : ℕ) : 1 ≤ dimension s D := by
  unfold dimension
  exact Nat.one_le_pow _ _ (by positivity)

lemma suspended_dimension (h : T.Good s D) (hs : 2 ≤ s) :
    (Period.H T.G).step = s-1 ∧
      ((Period.dim T.G+1)^(Period.H T.G).step)^2 ≤ dimension s D := by
  have he : (Period.H T.G).step = s-1 := by rw [Period.step_eq,h.2.1];omega
  refine ⟨he,?_⟩
  rw [he]
  refine Nat.pow_le_pow_left (Nat.pow_le_pow_left ?_ _) _
  have hd := Period.dim_bound T.G
  rw [h.2.1] at hd
  have ht := Nat.mul_le_mul_left (s-1) h.1
  omega

lemma Periodic.weaken [NeZero N] {f : ZMod N → ℂ} (h : Periodic s D L f) (hle : L ≤ L') :
    Periodic s D L' f := by
  obtain ⟨d,hd,G,hg,hr,hp,v,hv,F,hF,he⟩ := h
  exact ⟨d,hd,G,hg,hr,hp,v,hv,F,Transfer.weaken hF hle,he⟩

theorem Source.Good.pull (h : T.Good s D) (hs : 2 ≤ s) (he : UnitEmbed) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ZMod p → Vec T.d},
      T.G.Polynomial u → ∀ (t : ZMod N) (m : Fin (copies N p)),
        Periodic s (dimension s D) B (pullTest t m.val (fun y => conj (T.F (u y)))) := by
  obtain ⟨hstep,hdim⟩ := suspended_dimension h hs
  obtain ⟨L,hL,hF⟩ := h.2.2
  obtain ⟨C,hC,hpull⟩ := Period.pull_block T.G L hL
  obtain ⟨e,J,hstep',he',hr,hp,π,hext⟩ := he (Period.H T.G)
  obtain ⟨B,hB,hext'⟩ := hext C (zero_le_one.trans hC)
  refine ⟨B,hB,?_⟩
  intro N p _ _ u hu t m
  obtain ⟨w,hw,hwe⟩ := hu.lift_zmod
  obtain ⟨v,A,hv,hA,ha⟩ := hpull hw hF t m
  obtain ⟨F,hF',hπ⟩ := hext' A hA
  refine ⟨e,he'.trans hdim,J,hstep'.trans hstep,hr,hp,_,π.linear hv,F,hF',fun x => ?_⟩
  rw [Model.orbit,← π.pow,hπ]
  change conj (A ((Period.H T.G).orbit v x)) = _
  rw [ha]
  have hh (y : ZMod p) : T.F (w y.val) = T.F (u y) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hF.eq (hwe y.val)
  simp only [pullTest,atBlock,hh,map_mul,Complex.conj_ofReal]

theorem uniform_pull {S : Finset Source} (hs : 2 ≤ s) (he : UnitEmbed)
    (hg : ∀ T ∈ S, T.Good s D) :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ T ∈ S, ∀ {N p : ℕ} [NeZero N] [NeZero p]
      {u : ZMod p → Vec T.d}, T.G.Polynomial u → ∀ (t : ZMod N) (m : Fin (copies N p)),
        Periodic s (dimension s D) B (pullTest t m.val (fun y => conj (T.F (u y)))) := by
  classical
  choose B hb hp using fun T : S => (hg _ T.property).pull hs he
  refine ⟨8 + ∑ a : S, B a,le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hb a),?_⟩
  intro T hT N p _ _ u hu t m
  have h := Finset.single_le_sum (s := Finset.univ) (f := B) (fun a _ => hb a)
    (Finset.mem_univ (⟨T,hT⟩ : S))
  exact (hp ⟨T,hT⟩ hu t m).weaken (h.trans (le_add_of_nonneg_left (by norm_num)))

#print axioms Source.Good.pull
#print axioms uniform_pull
end Cyclic.Orders.Nil.Transfer
