import SharpControlQuotChart

/-!
# Rational passive sections from finitely many lifts

Linear lifts of the passive horizontal coordinates are corrected by a
vertical lift of the remaining centre. Right inverses need only work on
the image, so a dummy or redundant central coordinate is harmless.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse Finset
set_option autoImplicit false
variable {d r k : ℕ} {ι κ α : Type} {G : Model d}

def combo [Fintype α] (X : α → Vec d) (y : α → ℝ) := ∑ j, y j • X j

lemma Weighted.linear {f : Vec d → ℝ} (h : Weighted G.w k f) (hk : k ≤ 1) :
    IsLinearMap ℝ f := by
  induction h with
  | zero => exact ⟨by simp,by simp⟩
  | coord i => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | add _ _ ih ig =>
    have ha := ih hk
    have hb := ig hk
    exact ⟨fun x y => by simp only [ha.map_add,hb.map_add];ring,
      fun a x => by simp only [ha.map_smul,hb.map_smul,smul_add]⟩
  | scale c _ ih =>
    have ha := ih hk
    exact ⟨fun x y => by simp only [ha.map_add,mul_add],
      fun a x => by simp only [ha.map_smul,smul_eq_mul];ring⟩
  | @mul a b f g hf hg _ _ =>
    by_cases ha : a = 0
    · have hv (y) := hf.vanish (G.level_one y) (by omega)
      exact ⟨fun _ _ => by simp [hv],fun _ _ => by simp [hv]⟩
    have hv (y) := hg.vanish (G.level_one y) (by omega)
    exact ⟨fun _ _ => by simp [hv],fun _ _ => by simp [hv]⟩
  | mono _ _ ih => exact ih (by omega)

lemma Weighted.combo [Fintype α] {f : Vec d → ℝ} (h : Weighted G.w 1 f)
    (X : α → Vec d) (y : α → ℝ) :
    f (Transfer.combo X y) = ∑ i, y i * f (X i) := by
  let L := IsLinearMap.mk' f (h.linear le_rfl)
  change L (∑ i, y i • X i) = ∑ i, y i • L (X i)
  rw [map_sum]
  simp only [map_smul]

variable {x : Vec d → κ → ℝ} {v : Vec d → ι → ℝ}

lemma Generated.combo [Fintype α] {X : α → Vec d} (hX : ∀ j, RatVec (X j))
    {u : Vec d → α → ℝ} (hu : ∀ i, Generated x v (fun g => u g i)) (k : Fin d) :
    Generated x v (fun g => Transfer.combo X (u g) k) := by
  simp only [Transfer.combo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Generated.sum (f := fun i g => u g i * X i k) (fun i _ => ?_)
  obtain ⟨q,hq⟩ := hX i k
  simpa only [hq,mul_comm (X i k),mul_comm (q:ℝ)] using (hu i).scale q

lemma Weighted.generate {w : Fin d → ℕ} {f : Vec d → ℝ} (h : Weighted w k f)
    {p : Vec d → Vec d} (hp : ∀ i, Generated x v (fun g => p g i)) :
    Generated x v (fun g => f (p g)) := by
  induction h with
  | zero => exact .zero
  | coord i => exact hp i
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c
  | mul _ _ ih ig => exact ih.mul ig
  | mono _ _ ih => exact ih

lemma Generated.sub {f g : Vec d → ℝ} (hf : Generated x v f) (hg : Generated x v g) :
    Generated x v (fun u => f u - g u) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Generated.product {p q : Vec d → Vec d}
    (hp : ∀ i, Generated x v (fun g => p g i))
    (hq : ∀ i, Generated x v (fun g => q g i)) (G : Model d) (j : Fin d) :
    Generated x v (fun g => G.mul (p g) (q g) j) := by
  have hc {l f} (h : Cross G.w l f) : Generated x v (fun g => f (p g) (q g)) := by
    induction h with
    | zero => exact .zero
    | pair i k => exact (hp i).mul (hq k)
    | left i _ ih => exact (hp i).mul ih
    | right i _ ih => exact (hq i).mul ih
    | scale c _ ih => exact ih.scale c
    | add _ _ ih ig => exact ih.add ig
    | mono _ _ ih => exact ih
  simpa only [sub_add_cancel] using (hc (G.law j)).add ((hp j).add (hq j))

variable [Fintype κ] [DecidableEq ι] {τ : ι} {C : ι → Matrix κ κ ℚ}

namespace QuotChart
variable (S : QuotChart G r τ C)

lemma on_vertical {z : Vec d} (hz : G.level 2 z) : S.a z = 0 ∧ S.x z = 0 :=
  ⟨funext fun i => (S.a_deg i).vanish hz (by decide),
    funext fun i => (S.x_deg i).vanish hz (by decide)⟩

lemma vertical_add {z w : Vec d} (hz : G.level 2 z) (hw : G.level 2 w) :
    S.v (z+w) = S.v z + S.v w := by
  rw [← Resolution.vert_mul G hz hw]
  ext i
  rw [S.passive _ _ (S.on_vertical hz).1 (S.on_vertical hw).1 i]
  simp [(S.on_vertical hz).2,rationalBil]

lemma vertical_scale {z : Vec d} (hz : G.level 2 z) (a : ℝ) :
    S.v (a • z) = a • S.v z := by
  have h (b : ℝ) : G.level 2 (b • z) := by
    intro j hj
    simp only [Pi.smul_apply,hz j hj,smul_zero]
  let F : ℝ →+ (ι → ℝ) := AddMonoidHom.mk' (fun b => S.v (b • z))
    (fun b c => by rw [add_smul]; exact S.vertical_add (h b) (h c))
  have hc : Continuous F := continuous_pi fun i =>
    (S.v_deg i).continuous.comp (continuous_id.smul continuous_const)
  have he := map_real_smul F hc a 1
  change S.v ((a • (1:ℝ)) • z) = a • S.v ((1:ℝ) • z) at he
  simpa using he

lemma vertical_sum [Fintype α] {Z : α → Vec d} (hz : ∀ i, G.level 2 (Z i)) (u : α → ℝ) :
    G.level 2 (combo Z u) ∧ S.v (combo Z u) = ∑ i, u i • S.v (Z i) := by
  suffices ∀ s : Finset α, G.level 2 (∑ i ∈ s, u i • Z i) ∧
      S.v (∑ i ∈ s, u i • Z i) = ∑ i ∈ s, u i • S.v (Z i) from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨G.level_zero _,funext fun i => (S.v_deg i).vanish
      (G.level_zero 4) (by unfold Shift.centerWt;split <;> decide)⟩
  | insert i s hi ih =>
    have ht : G.level 2 (u i • Z i) := fun j hj => by
      simp only [Pi.smul_apply,hz i j hj,smul_zero]
    rw [sum_insert hi,sum_insert hi,S.vertical_add ht ih.1,S.vertical_scale (hz i),ih.2]
    exact ⟨fun j hj => by rw [Pi.add_apply,ht j hj,ih.1 j hj,zero_add],rfl⟩

#print axioms vertical_sum
#print axioms Generated.product
end QuotChart
end Cyclic.Sharp.Transfer
