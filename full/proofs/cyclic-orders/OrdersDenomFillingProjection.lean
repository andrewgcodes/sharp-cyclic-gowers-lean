import OrdersAgreementDefs
import OrdersMomentsBase
import ShortRank

/-! Lift boundedly many integral relations to a free abelian group.
The same scaled projection kills all relations integrally and acts
by a unit on their evaluation in the prime-power target. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {k u t a b p d N D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]

namespace Filling

open scoped Matrix

abbrev Z (d : ℕ) := Fin d → ℤ

lemma divide (p a b q : ℕ) [hp : Fact (Nat.Prime p)] (hq : 0 < q) (h : q < p) :
    ∃ L : Domain p a b →+ Domain p a b, ∀ x, L (q • x) = x := by
  have hc : q.Coprime (p^a) :=
    Nat.Coprime.pow_right a (hp.out.coprime_iff_not_dvd.mpr
      (fun hd => h.not_ge (Nat.le_of_dvd hq hd))).symm
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime q (p^a)).mpr hc
  refine ⟨AddMonoidHom.mk' (fun x i => (↑(v⁻¹):ZMod (p^a)) * x i)
    (by intro x y; funext i; rw [Pi.add_apply,Pi.add_apply,mul_add]),?_⟩
  intro x
  funext i
  change (↑(v⁻¹):ZMod (p^a)) * (q • x i) = x i
  rw [nsmul_eq_mul,← hv,← mul_assoc,Units.inv_mul,one_mul]

theorem lift_relations {ι : Type} [Fact (Nat.Prime p)]
    (hn : 2 ≤ N) (hd : d ≤ N) (hp : 2^(N^5) < p)
    (A : ι → Z d) (ha : ∀ i j, (A i j).natAbs ≤ 2^N)
    (f : Z d →+ Domain p a b) (hf : ∀ i, f (A i) = 0) :
    ∃ (T : Z d →+ Z d) (L : Z d →+ Domain p a b),
      (∀ j l, (T (Pi.single j 1) l).natAbs ≤ 2^(N^5)) ∧
      (∀ i, T (A i) = 0) ∧ ∀ x, L (T x) = f x := by
  obtain ⟨P⟩ := Short.exists_pivot A ha
  have hB := Short.bound_le hn hd (le_refl (2^N))
  obtain ⟨g,hg⟩ := divide p a b P.D P.D_pos
    (lt_of_le_of_lt (P.D_le.trans (Short.height_le_bound.trans hB)) hp)
  let T := P.proj.mulVecLin.toAddMonoidHom
  let Y := fun i : Fin d => f (Pi.single i 1)
  have he (z : Z d) : Denom.Exact.ev Y z = f z := by
    have hz : ∑ i, z i • (Pi.single i 1 : Z d) = z := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    exact (congrArg f hz).symm.trans (by rw [map_sum]; simp only [map_zsmul]; rfl) |>.symm
  refine ⟨T,g.comp f,?_,fun i => P.proj_kills i,fun z => ?_⟩
  · intro j l
    change ((P.proj *ᵥ Pi.single j 1) l).natAbs ≤ _
    rw [Matrix.mulVec_single_one]
    exact (P.proj_le l j).trans hB
  · change g (f (P.proj *ᵥ z)) = f z
    rw [← he,Short.Rank.eval_projection]
    simp only [he,hf,smul_zero,sum_const_zero,sub_zero,hg]

#print axioms divide
#print axioms lift_relations
end Filling
end Cyclic.Orders.Agreement
end
