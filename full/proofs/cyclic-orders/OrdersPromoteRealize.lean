import OrdersPromoteLeading
import OrdersPromoteFiltration
import OrdersPromoteFace

/-! A scaled word is realized to its leading order by a bounded
commutator. Coordinate sets split at each internal vertex. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open Finset Sharp.Vertical
open Model (face Cube)
open scoped Classical
set_option autoImplicit false
variable {d i l j B a : ℕ} {G H : Model d} {π : G.Hom H} {δ η : ℝ}
  {s t : Vertex a} {z w : Vec d}

def Realized (π : G.Hom H) (s : Vertex a) (i : ℕ) (z : Vec d) (δ : ℝ) : Prop :=
  ∃ x, Lead H i (π.toFun x) z ∧ G.Changes (face s ∅ x) δ

lemma Changes_zero (G : Model d) (a : ℕ) (hδ : 0 ≤ δ) :
    G.Changes (fun _ : Vertex a => 0) δ := (Cube.const G 0).changes.mono hδ

namespace Realized

lemma mono (h : Realized π s i z δ) (hδη : δ ≤ η) : Realized π s i z η := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x,hx,h.mono hδη⟩

lemma deeper (hz : H.level (i+1) z) (hδ : 0 ≤ δ) : Realized π s i z δ := by
  refine ⟨0,⟨by rw [π.zero]; exact H.level_zero _,?_⟩,?_⟩
  · intro b hb
    rw [π.zero,H.log_zero,zero_sub,Pi.neg_apply,hz b hb,neg_zero]
  have he : face s ∅ (0 : Vec d) = fun _ => 0 := by funext u; simp [face]
  rw [he]
  exact Changes_zero G _ hδ

lemma add (h : Realized π s i z δ) (h' : Realized π s i w η) (hi : 1 ≤ i) :
    Realized π s i (z+w) (δ+η) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,h'⟩ := h'
  refine ⟨G.mul x y,by rw [π.mul]; exact hx.add hy hi,?_⟩
  have he : face s ∅ (G.mul x y) = fun u => G.mul (face s ∅ x u) (face s ∅ y u) := by
    funext u
    by_cases hu : s ⊆ u <;> simp [face,hu]
  rw [he]
  exact h.mul h'

lemma bracket (h : Realized π s i z δ) (h' : Realized π t l w η) :
    Realized π (s ∪ t) (i+l) (extendC H.bracketQ z w) (δ+η+(η+δ)) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,h'⟩ := h'
  refine ⟨G.comm x y,by rw [π.comm]; exact hx.bracket hy,?_⟩
  have he : face (s ∪ t) ∅ (G.comm x y) =
      fun u => G.comm (face s ∅ x u) (face t ∅ y u) := by
    funext u
    by_cases hu : s ⊆ u <;> by_cases hv : t ⊆ u <;> simp [face,hu,hv,union_subset_iff,Model.comm]
  rw [he]
  exact h.comm h'

end Realized

lemma split (s : Vertex a) (hs : s.card ≤ i+l) :
    ∃ u v : Vertex a, u.card ≤ i ∧ v.card ≤ l ∧ u ∪ v = s := by
  obtain ⟨u,hu,hcard⟩ := exists_subset_card_eq (min_le_right i s.card)
  exact ⟨u,s \ u,by omega,by rw [card_sdiff_of_subset hu]; omega,union_sdiff_of_subset hu⟩

lemma cost_add (hi : 1 ≤ i) (hl : 1 ≤ l) (hδ : 0 ≤ δ) :
    4^i*δ + 4^l*δ + (4^l*δ + 4^i*δ) ≤ 4^(i+l)*δ := by
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show (1:ℝ) ≤ 4 by norm_num) (show i+1 ≤ i+l by omega)) hδ
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show (1:ℝ) ≤ 4 by norm_num) (show l+1 ≤ i+l by omega)) hδ
  rw [pow_succ] at hu hv
  linarith

variable (h : Upgrade G H j B π)

def Basic (G : Model d) (a j B : ℕ) (δ : ℝ) :=
  ∀ (s : Vertex a), s.card = j → ∀ x, G.log x ∈ realSpace (G.faceSpace j B) →
    G.Changes (face s ∅ x) δ

theorem Upgrade.layer (i : ℕ) (x : Vec d) :
    H.level i (extendQ (π.logQ h.cont) x) ↔ x ∈ realSpace (filtration G j B i) := by
  have he := h.level i (G.exp x)
  rw [← H.log_level,← π.logQ_map h.cont,G.log_exp] at he
  exact he

theorem Upgrade.realize (hj : 3 ≤ j) (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    {x : VecQ d} (hx : Letter G j B i x) (s : Vertex a) (hs : s.card ≤ i) (r : ℝ) :
    Realized π s i (extendQ (π.logQ h.cont) (r • realQ x)) (4^i * δ) := by
  induction hx generalizing s r with
  | @old i x hi hx =>
    let z := G.exp (r • realQ x)
    have hz : G.level i z := (G.exp_level _ _).mpr ((G.mem_layerQ _ _).mp
      (Submodule.smul_mem _ _ (realSpace_mem hx)))
    refine ⟨z,?_,(Cube.basic s ∅ (by simp) (G.level_mono (by simpa using hs) hz)).changes.mono
      (by positivity)⟩
    have he := π.logQ_map h.cont z
    rw [show G.log z = _ from G.log_exp _] at he
    rw [he]; exact Lead.exact_log (π.level i _ hz)
  | @new x hx =>
    let z := G.exp (r • realQ x)
    have hz : G.log z ∈ realSpace (G.faceSpace j B) := by
      rw [show G.log z = _ from G.log_exp _]
      exact Submodule.smul_mem _ _ (realSpace_mem hx)
    have hlev : H.level j (π.toFun z) := (h.level _ _).mpr (by rwa [face_eq G hj])
    have he := π.logQ_map h.cont z
    rw [show G.log z = _ from G.log_exp _] at he
    refine ⟨z,by rw [he]; exact Lead.exact_log hlev,?_⟩
    rcases hs.eq_or_lt with heq | hlt
    · exact (hb s heq z hz).mono (le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num)))
    have hz' := (G.log_mem_layerQ _ _).mp (realSpace_mono (G.faceSpace_le j B) hz)
    exact (Cube.basic s ∅ (by simp) (G.level_mono (by simp; omega) hz')).changes.mono
      (by positivity)
  | @bracket i l x y hx hy ih ig =>
    obtain ⟨u,v,hu,hv,rfl⟩ := split s hs
    have hre := ((ih u hu r).bracket (ig v hv 1)).mono (cost_add (hx.pos hj) (hy.pos hj) hδ)
    rw [one_smul,← Model.map_extendC _ (π.logQ_logMul h.cont),map_smul,LinearMap.smul_apply,
      extendC_apply] at hre
    exact hre

#print axioms Upgrade.realize
end Cyclic.Orders.Nil.Promote
end
