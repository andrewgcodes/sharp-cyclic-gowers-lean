import SharpControlSparse
import SharpCoordHaarDefs

/-!
# Pulling the realization of a split test through a factor

Only the integer orbit in the source is lifted. Composition on the
factor and passage to its cover take place before periodization.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse
open scoped NNReal Matrix
set_option autoImplicit false
variable {d e r D : ℕ} {G : Model d} {Y : Model e}

/-- The map on cosets induced by a filtered lattice homomorphism. -/
def quotientMap (π : G.Hom Y) : G.Space → Y.Space :=
  Quotient.lift (fun x : G.Point => Y.project (π.toFun x))
    (fun _ _ h => Y.project_eq.mpr (π.equiv (QuotientGroup.leftRel_apply.mp h)))

@[simp] theorem quotientMap_project (π : G.Hom Y) (x : Vec d) :
    quotientMap π (G.project x) = Y.project (π.toFun x) := rfl

lemma quotientMap_continuous {π : G.Hom Y} (hπ : Continuous π.toFun) :
    Continuous (quotientMap π) :=
  (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr (Y.project_continuous.comp hπ)

lemma quotientMap_surjective {π : G.Hom Y} (hπ : Function.Surjective π.toFun) :
    Function.Surjective (quotientMap π) := by
  intro y
  obtain ⟨u,rfl⟩ := Y.project_surjective y
  obtain ⟨x,rfl⟩ := hπ u
  exact ⟨_,quotientMap_project π x⟩

theorem Source.Cover.pullback {F : Vec e → ℂ}
    (h : (Source.mk e Y F).Cover D) (π : G.Hom Y) :
    (Source.mk d G (fun x => F (π.toFun x))).Cover D := by
  obtain ⟨hi,k,hk,H,hr,hp,L,hl,hF,hdec,he⟩ := h
  refine ⟨?_,k,hk,H,hr,hp,L,hl,hF,hdec,?_⟩
  · intro x b hb
    exact hi.eq (π.equiv (G.equiv_mul hb x).symm)
  intro u hu
  obtain ⟨v,hv,hvu⟩ := (π.polynomial hu.polynomial).lift
  obtain ⟨w,hw,hwv⟩ := he v hv
  exact ⟨w,hw,fun n => (hwv n).trans (hi.eq (hvu n))⟩

lemma decoder_on_factor {F : Y.Space → ℂ} {L : ℝ≥0} (hL : LipschitzWith L F)
    (hb : ∀ y, ‖F y‖ ≤ 1) :
    Y.Decoder 1 L (fun x => F (Y.project x)) := by
  refine ⟨fun x => hb _,fun x y => ?_⟩
  simpa only [dist_eq_norm_sub,Y.dist_project] using hL.dist_le_mul (Y.project x) (Y.project y)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {τ : ι} {C : ι → Matrix κ κ ℚ}

theorem Split.pullback (S : Split Y r τ C)
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (π : G.Hom Y) {q : G.Space → Y.Space}
    (hπ : ∀ x, q (G.project x) = Y.project (π.toFun x))
    {F : Y.Space → ℂ} {L : ℝ≥0} (hL : LipschitzWith L F) (hb : ∀ y, ‖F y‖ ≤ 1) :
    (Source.mk d G (fun x => F (q (G.project x)))).Cover D := by
  have h := (S.cover_rank (s := Source.mk e Y (fun x => F (Y.project x)))
    (decoder_on_factor hL hb) L.coe_nonneg).mono hd
  simp only [hπ]
  exact h.pullback π

#print axioms quotientMap_continuous
#print axioms Source.Cover.pullback
#print axioms Split.pullback
end Cyclic.Sharp.Transfer
