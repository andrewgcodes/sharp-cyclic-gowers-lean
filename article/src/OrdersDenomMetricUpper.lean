import OrdersDenomMetricDescend
import OrdersPromoteUpperDefs
import OrdersCoefficientsUses

/-! The common upper cochain has one fixed sign on its source alphabet.
This sign costs nothing in either the provenance or the common integral box. -/
noncomputable section
namespace Cyclic.Orders.Agreement.MetricFaces
open Finset Coefficients Denom.Exact Moments Cube
open scoped Classical
set_option autoImplicit false
variable {k j d n D L F G : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {B : Balls V} {A : Word k → Params k H → V} {T : H → V} {P : Fin d → V}
  {R : Params (k-j) H → V} {η : ℝ}

lemma signed_uses {S U : Finset V} (u : Word k)
    (h : U ⊆ S.image (fun x => sign u • x)) {x : V} (hx : Uses n U x) : Uses n S x := by
  obtain ⟨m,hm,Q,hQ,hr⟩ := hx
  have hh (i) := mem_image.mp (h (hQ i))
  choose f hf he using hh
  refine ⟨m,hm,f,hf,?_⟩
  have hq : Q = fun i => sign u • f i := funext (fun i => (he i).symm)
  rw [hq] at hr
  rcases neg_one_pow_eq_or ℤ u.card with hpos | hneg
  · simpa only [sign,hpos,one_smul] using hr
  simp only [sign,hneg,neg_one_smul] at hr
  obtain ⟨m,z,hm,hm',hz,hx⟩ := hr
  refine ⟨m,fun i => -z i,hm,hm',by simpa only [Int.natAbs_neg] using hz,?_⟩
  rw [hx]
  simp [ev]

lemma source [Fintype H] (h : UpperResult B D A j η R)
    (ha : (values (Function.uncurry A)).card ≤ 2^L) :
    (values R).card ≤ 2^L ∧
    ∀ {n : ℕ} {x : V}, Uses n (values R) x → Uses n (values (Function.uncurry A)) x := by
  obtain ⟨u,_,hu⟩ := h.source
  have he : values R ⊆ (values (Function.uncurry A)).image (fun x => sign u • x) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc⟩ := hu z
    exact mem_image.mpr ⟨A u c,value_mem (Function.uncurry A) (u,c),hc.symm⟩
  exact ⟨(card_le_card he).trans (card_image_le.trans ha),fun {_ _} => signed_uses u he⟩

lemma signed_thick (u : Word k) {x : V} (h : Thick B D (IBox n P) x) :
    Thick B D (IBox n P) (sign u • x) := by
  rcases neg_one_pow_eq_or ℤ u.card with hpos | hneg
  · simpa only [sign,hpos,one_smul] using h
  rw [sign,hneg,neg_one_smul]
  obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := h
  exact ⟨-ev P z,⟨fun i => -z i,by simpa only [Int.natAbs_neg] using hz,
    by simp [ev]⟩,by simpa only [neg_sub,neg_sub_neg] using B.inv he⟩

def cost (F G : ℕ) := 2*F + G*F

lemma cost_pos (hF : 1 ≤ F) (G : ℕ) : 1 ≤ cost F G := by
  unfold cost
  omega

lemma compare_top [Fintype H] (hF : 1 ≤ F) (hη : 0 ≤ η) (hn : 1 ≤ n)
    (h : UpperResult B (F*D) A j ((F:ℝ)*η) R)
    (he : pr (fun c => ¬Thick B (n*(F*D)) (IBox n P)
      (R c - alt (fun w => T (slot w c)))) ≤ (G:ℝ)*((F:ℝ)*η))
    (u : Word k) (hu : u.card = j) :
    pr (fun c => ¬fits B D A T P (cost F G*n) u c) ≤ (cost F G:ℝ)*η := by
  have hpr := (pr_upperProj u hu _).le.trans he
  have hcost : (F:ℝ)*η + G*(F*η) ≤ (cost F G:ℝ)*η := by
    unfold cost
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F) hη]
  refine le_trans (combine (h.compare u hu) hpr ?_) hcost
  intro c hc hg
  apply not_not.mpr
  have hs := signed_thick u (not_not.mp hg)
  rw [smul_sub,← face_upperProj u hu T c] at hs
  obtain ⟨y,hy,hnear⟩ := hs
  refine ⟨y,hy.mono (Nat.le_mul_of_pos_left n (cost_pos hF G)),?_⟩
  have hb : F*D + n*(F*D) ≤ cost F G*n*D := by
    calc
      _ ≤ n*(F*D) + n*(F*D) := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hn) _
      _ = 2*F*n*D := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  apply B.mono hb
  convert B.triangle (not_not.mp hc) hnear using 1
  abel

#print axioms compare_top
end Cyclic.Orders.Agreement.MetricFaces
end
