import OrdersPromoteIdeal
import OrdersShortLie
import OrdersControlReweight

/-! Enlarge the filtration by assigning weight j to the common kernel.
The new step is at most twice the old step, before truncation. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open Module Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d i l j B : ℕ} {G : Model d} {x y : VecQ d}

inductive Letter (G : Model d) (j B : ℕ) : ℕ → VecQ d → Prop where
  | old {i : ℕ} {x : VecQ d} (hi : 1 ≤ i) (hx : x ∈ G.layerQ i) : Letter G j B i x
  | new {x : VecQ d} (hx : x ∈ G.faceSpace j B) : Letter G j B j x
  | bracket {i l : ℕ} {x y : VecQ d} (hx : Letter G j B i x) (hy : Letter G j B l y) :
      Letter G j B (i+l) (G.bracketQ x y)

theorem Letter.pos (h : Letter G j B i x) (hj : 3 ≤ j) : 1 ≤ i := by
  induction h <;> omega

theorem Letter.original (h : Letter G j B i x) (hj : 3 ≤ j) :
    ∃ r, i ≤ 2*r ∧ x ∈ G.layerQ r := by
  induction h with
  | @old i x hi hx => exact ⟨i,by omega,hx⟩
  | new hx => exact ⟨j-1,by omega,G.faceSpace_le j B hx⟩
  | bracket _ _ hx hy =>
    obtain ⟨p,hp,he⟩ := hx
    obtain ⟨q,hq,hf⟩ := hy
    exact ⟨p+q,by omega,G.bracketQ_layer he hf⟩

theorem Letter.low (h : Letter G j B i x) (hj : 3 ≤ j) :
    x ∈ G.layerQ (min i (j-1)) ∧ (j ≤ i → x ∈ G.faceSpace j B) := by
  induction h with
  | old _ hx => exact ⟨G.layerQ_antitone (min_le_left _ _) hx,
      fun hi => G.le_faceSpace j B (G.layerQ_antitone hi hx)⟩
  | new hx =>
    exact ⟨G.layerQ_antitone (min_le_right _ _) (G.faceSpace_le j B hx),fun _ => hx⟩
  | bracket hx hy hxl hyl =>
    have := hx.pos hj
    have := hy.pos hj
    have hb := G.bracketQ_layer hxl.1 hyl.1
    exact ⟨G.layerQ_antitone (by omega) hb,
      fun _ => G.le_faceSpace j B (G.layerQ_antitone (by omega) hb)⟩

def generators (G : Model d) (j B i : ℕ) : Set (VecQ d) :=
  {x | ∃ l, i ≤ l ∧ Letter G j B l x}

def filtration (G : Model d) (j B i : ℕ) : Submodule ℚ (VecQ d) :=
  Submodule.span ℚ (generators G j B i)

lemma Letter.mem (h : Letter G j B i x) : x ∈ filtration G j B i :=
  Submodule.subset_span ⟨i,le_rfl,h⟩

lemma antitone (G : Model d) (j B : ℕ) : Antitone (filtration G j B) := by
  intro i l hil
  apply Submodule.span_mono
  rintro _ ⟨m,hl,h⟩
  exact ⟨m,hil.trans hl,h⟩

lemma old_le (G : Model d) (j B i : ℕ) : G.layerQ i ≤ filtration G j B i := by
  intro x hx
  by_cases hi : 1 ≤ i
  · exact (Letter.old hi hx).mem
  exact antitone G j B (by omega : i ≤ 1) (Letter.old (i := 1) le_rfl
    (show x ∈ G.layerQ 1 by simp)).mem

lemma low_eq (G : Model d) (hj : 3 ≤ j) (B : ℕ) (hi : i < j) :
    filtration G j B i = G.layerQ i := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (old_le G _ _ _)
  rintro x ⟨l,hl,hx⟩
  exact G.layerQ_antitone (by omega) (hx.low hj).1

lemma face_eq (G : Model d) (hj : 3 ≤ j) (B : ℕ) :
    filtration G j B j = G.faceSpace j B := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (fun _ h => (Letter.new h).mem)
  rintro x ⟨l,hl,hx⟩
  exact (hx.low hj).2 hl

lemma ending (G : Model d) (hj : 3 ≤ j) (B : ℕ) :
    filtration G j B (2*G.step+1) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro x ⟨l,hl,hx⟩
  obtain ⟨r,hr,h⟩ := hx.original hj
  rw [← G.layerQ_end]
  exact G.layerQ_antitone (by omega) h

lemma bracket (G : Model d) (j B i l : ℕ) :
    ∀ x ∈ filtration G j B i, ∀ y ∈ filtration G j B l,
      G.bracketQ x y ∈ filtration G j B (i+l) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => intro y _; simp
  | add _ _ _ _ ha hb =>
    intro y hy
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ (ha y hy) (hb y hy)
  | smul a _ _ ha =>
    intro y hy
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ a (ha y hy)
  | mem x hx =>
    obtain ⟨u,hu,hx⟩ := hx
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha
    | mem y hy =>
      obtain ⟨v,hv,hy⟩ := hy
      exact antitone G j B (Nat.add_le_add hu hv) (hx.bracket hy).mem

structure Upgrade (G H : Model d) (j B : ℕ) (π : G.Hom H) : Prop where
  step : H.step = 2*G.step
  cont : Continuous π.toFun
  bij : Function.Bijective π.toFun
  lat : ∀ x, integral (π.toFun x) ↔ integral x
  level : ∀ i x, H.level i (π.toFun x) ↔ G.log x ∈ realSpace (filtration G j B i)

theorem upgrade (G : Model d) (hj : 3 ≤ j) (B : ℕ) :
    ∃ (H : Model d) (π : G.Hom H), Upgrade G H j B π := by
  obtain ⟨H,hs,π,hc,hb,hl,hp⟩ := G.reweight (filtration G j B) (2*G.step)
    (antitone G j B) (ending G hj B) (old_le G j B) (bracket G j B)
  exact ⟨H,π,hs,hc,hb,hl,hp⟩

#print axioms low_eq
#print axioms face_eq
#print axioms upgrade
end Cyclic.Orders.Nil.Promote
end
