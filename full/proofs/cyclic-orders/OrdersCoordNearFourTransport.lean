import OrdersCoordNearFourRound
import OrdersUnitsNearFourGateCost

/-! Transport a bounded lift, recording a nearest lattice clock and
the resulting phase modulo one. All errors are in the small matrix
displacement or the bounded-coefficient residual. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Coord.Resolution (IsZ)
open scoped Matrix Classical
set_option autoImplicit false
variable {r s p : ℕ} {R D d : ℝ} (G : Gate r s)

def Transport (t : ZMod p) (v' : Vec r) (t' : ZMod p)
    (a : Point r s) (d : ℝ) : Prop :=
  ∀ n : ℤ, |(t.val:ℝ)/p+n| ≤ 1 →
    ∃ (b : Point r s) (m : ℤ), G.Admits v' b ∧ ‖b-a‖ ≤ d ∧
      |(t'.val:ℝ)/p + m - ((t.val:ℝ)/p+n)| ≤ d ∧
      ∃ k : ℤ, |((t'.val:ℝ)/p+m)*G.phase b - ((t.val:ℝ)/p+n)*G.phase a - k| ≤ d

lemma transport {v v' : Vec r} {t t' : ZMod p}
    {A Λ : ShearMatrix (r+1) s} (hA : (shear (r+1) s).Valid 1 (fun _ => A))
    (hΛ : (shear (r+1) s).Valid 1 (fun _ => Λ)) (hi : ∀ i j, IsZ (Λ i j))
    (hD : 0 ≤ D) (he : ∀ i j, |A i j - (if i=j then 1 else 0)| ≤ D)
    (hmat : A * G.B (input v t) = G.B (input v' t') * Λ)
    (hR : 1 ≤ R) (hd : (2*R+2)*d < 1) (hd' : 0 ≤ d)
    (hsize : (Fintype.card (Letter (r+1) s):ℝ)*(D*R^2) ≤ d)
    {a : Point r s} (ha : G.Admits v a) (hb : ‖a‖ ≤ R) :
    G.Transport t v' t' a d := by
  intro n hn
  obtain ⟨c,h,hc,hact,hphase⟩ := G.before ha t n
  let X : Vec (r+1) := Fin.cons ((t.val:ℝ)/p+n) a.1
  have hX : ‖X‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa only [X,Fin.cons_zero,Real.norm_eq_abs] using hn.trans hR
    | succ i => simpa only [X,Fin.cons_succ] using
        (norm_le_pi_norm a.1 i).trans ((norm_fst_le a).trans hb)
  have hv : G.B (input v' t') *ᵥ (Λ *ᵥ c) = A *ᵥ col X a.2 (square X) h := by
    rw [Matrix.mulVec_mulVec,← hmat,← Matrix.mulVec_mulVec,hact]
  have hnear (i) : |(G.B (input v' t') *ᵥ (Λ *ᵥ c)) i - col X a.2 (square X) h i| ≤ d := by
    rw [hv]
    exact small_action hR hX ((norm_snd_le _).trans hb) h A hA hD he hsize i
  obtain ⟨Z,W,g,hZ,hW,hZX,hWY,hgh,hs⟩ :=
    G.round_column (hc.lattice Λ hΛ hi) hR hd hd' hX hnear
  obtain ⟨m,hm⟩ := hZ 0
  have he₀ : Z 0 = (t'.val:ℝ)/p + m := by
    simp only [Pi.sub_apply,input,Fin.cons_zero] at hm
    linarith only [hm]
  refine ⟨(tail Z,W),m,⟨?_,hW⟩,?_,?_,?_⟩
  · have he := tail_integral hZ
    change Nil.integral (tail Z - tail (input v' t')) at he
    rw [tail_input] at he
    exact he
  · apply max_le _ hWY
    refine (pi_norm_le_iff_of_nonneg hd').mpr ?_
    intro i
    simpa only [Pi.sub_apply,X,Fin.cons_succ] using!
      (norm_le_pi_norm (Z-X) i.succ).trans hZX
  · simpa only [X,Pi.sub_apply,Fin.cons_zero,Real.norm_eq_abs,he₀] using
      (norm_le_pi_norm (Z-X) 0).trans hZX
  obtain ⟨k,hk⟩ := hphase
  obtain ⟨l,hl⟩ := hs
  rw [he₀] at hl
  refine ⟨k-l,?_⟩
  rw [Int.cast_sub,← hk,← hl]
  convert hgh using 2
  ring

lemma restore {a b : Point r s} {T T' : ℝ} {k : ℤ} (hR : 1 ≤ R)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hd : ‖b-a‖ ≤ d)
    (ht : |T| ≤ 1) (ht' : |T'-T| ≤ d)
    (h : |T'*G.phase b - T*G.phase a - k| ≤ d) :
    |T'*G.α b.1 b.2 - T*G.α a.1 a.2 - k| ≤ 3*cost r s R*d := by
  have h0 := (norm_nonneg _).trans hd
  have hcost := one_le_cost r s hR
  have hcost' := zero_le_one.trans hcost
  have he := G.E_lip R hR b.1 b.2 a.1 a.2 ((norm_fst_le _).trans hb)
    ((norm_snd_le _).trans hb) ((norm_fst_le _).trans ha) ((norm_snd_le _).trans ha)
  have hf := G.E_bound R hR b.1 b.2 ((norm_fst_le _).trans hb) ((norm_snd_le _).trans hb)
  have he' : |G.E b.1 b.2 - G.E a.1 a.2| ≤ cost r s R*d :=
    he.trans (mul_le_mul_of_nonneg_left hd hcost')
  calc
    _ = |(T'*G.phase b - T*G.phase a - k) + (T'-T)*G.E b.1 b.2 +
        T*(G.E b.1 b.2 - G.E a.1 a.2)| := by unfold phase; congr 1; ring
    _ ≤ d + d*cost r s R + 1*(cost r s R*d) := by
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (abs_add_le _ _).trans
        rw [abs_mul]
        exact add_le_add h (mul_le_mul ht' hf (abs_nonneg _) h0)
      rw [abs_mul]
      exact mul_le_mul ht he' (abs_nonneg _) zero_le_one
    _ ≤ _ := by nlinarith

#print axioms transport
#print axioms restore
end Cyclic.Orders.NearFour.Gate
