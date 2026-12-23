import SharpControlQuotMap

/-!
# The exact kernel of the sparse homomorphism

The constant term detects all retained coordinates. The remaining
terms vanish on the common zero fibre by normality. Lattice lifts
therefore only have to agree in the retained passive coordinates.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer.QuotSplit
open Coord Sparse
open scoped Matrix
set_option autoImplicit false
variable {d r D : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}
  (S : QuotSplit G r τ C) {g h : Vec d}

lemma central_zero : S.v 0 = 0 := by
  funext i
  exact (S.v_deg i).vanish (G.level_zero 4) (by unfold Shift.centerWt;split <;> decide)

lemma residue_passive (hg : S.a g = 0) : S.residue g 0 = g := by
  simpa only [hg,map_zero,Model.zero_mul] using S.recover g

lemma kernel_zero : S.Kernel 0 := ⟨S.active_zero,S.horizontal_zero,S.central_zero⟩

lemma kernel_of_same (hg : S.a g = 0) (hh : S.a h = 0) (hx : S.x g = S.x h)
    (hv : S.v g = S.v h) : S.Kernel (G.mul (G.inv g) h) := by
  have he : S.a (G.inv g) = 0 := by rw [S.active_inv,hg,neg_zero]
  refine ⟨by rw [S.active_mul,he,hh,add_zero],by rw [S.horizontal_mul,S.horizontal_inv,hx,neg_add_cancel],?_⟩
  funext i
  rw [S.passive _ _ he hh,← hx,← hv,← S.passive _ _ he hg,G.inv_mul,S.central_zero]

lemma kernel_residue (h : S.Kernel g) (u : Vec r) : S.v (S.residue g u) = 0 := by
  rw [residue,h.1,add_zero]
  exact S.normal _ h.1 h.2.1 h.2.2 u

variable [Fintype ι] (M : Data C t)

lemma kernel_iff : S.embed M g = 0 ↔ S.Kernel g := by
  rw [← (S.embed_filtered M).zero]
  constructor
  · intro he
    have he' := Shift.pack_inj τ he
    have ha : S.a g = 0 := (congrArg Shift.Elt.a he').trans S.active_zero
    have hp : S.values M g 0 = S.values M 0 0 :=
      congrArg Shift.Elt.p he'
    have h1 := M.cover_inj (x := S.x g) (y := S.x 0)
      (v := S.v (S.residue g 0)) (w := S.v (S.residue 0 0)) hp
    rw [S.residue_passive ha,S.residue_passive S.active_zero,
      S.horizontal_zero,S.central_zero] at h1
    exact ⟨ha,h1⟩
  intro hg
  unfold embed
  apply congrArg (Shift.pack τ)
  apply Shift.ext_eval
  · exact hg.1.trans S.active_zero.symm
  intro u
  rw [S.element_eval,S.element_eval,values,values,S.kernel_residue hg,
    S.kernel_residue S.kernel_zero,hg.2.1,S.horizontal_zero]

lemma embed_eq : S.embed M g = S.embed M h ↔ S.Kernel (G.mul (G.inv g) h) := by
  let J := Shift.model κ t r τ
  rw [← S.kernel_iff M,(S.embed_filtered M).mul,(S.embed_filtered M).inv]
  constructor
  · intro he; rw [he,Model.inv_mul]
  intro he
  exact (J.inv_inv _).symm.trans (J.inv_unique he)

lemma lift_lattice (g : Vec d) (hi : integral (S.embed M g)) :
    ∃ y, integral y ∧ S.embed M g = S.embed M y := by
  have hi' := (Shift.integral_pack τ (S.element M g)).mp hi
  have ha : integral (S.a g) := hi'.1
  let u := S.residue g 0
  have hp : Lattice (S.values M g 0) := hi'.2.1
  obtain ⟨hx,hv⟩ := (M.cover_lattice _ _).mp hp
  have hu : ∀ j, Whole (S.x u j) := by
    intro j
    change Whole (S.x (S.residue g 0) j)
    rw [S.horizontal_residue]
    obtain ⟨b,hb⟩ := hx j
    exact ⟨(M.q:ℤ)*b,by rw [Int.cast_mul,Int.cast_natCast,hb]⟩
  have hua : S.a u = 0 := S.active_residue g 0
  obtain ⟨w,hw,hw',hx',hv'⟩ := S.lift u hua hu hv
  have he : S.embed M w = S.embed M u := (S.embed_eq M).mpr
    (S.kernel_of_same hw' hua hx' hv')
  refine ⟨_,G.mul_integral (S.sec_int _ ha) hw,?_⟩
  rw [(S.embed_filtered M).mul,he,← (S.embed_filtered M).mul]
  exact congrArg (S.embed M) (S.recover g).symm

lemma constant {F : Vec d → ℂ} (hF : S.Invariant F) (g h : Vec d)
    (he : S.embed M g = S.embed M h) : F g = F h := by
  have hh := hF g _ ((S.embed_eq M).mp he)
  rwa [G.mul_inv_cancel,eq_comm] at hh

variable {s : Source} {L : ℝ}

theorem cover (T : QuotSplit s.G r τ C) (M : Data C t) (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (hi : T.Invariant s.F) (hd : Shift.dim κ t r ≤ D) : s.Cover D := by
  have hh := Shift.heights κ t r τ
  exact Source.cover_of_kernel hF hL hd hh.1 hh.2 (T.embed_filtered M)
    (T.embed_continuous M) (fun i => T.embed_rational M (axis_rat i))
    (T.lift_lattice M) (T.constant M hi)

theorem cover_rank (T : QuotSplit s.G r τ C) (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (hi : T.Invariant s.F) (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D) :
    s.Cover D := by
  obtain ⟨M⟩ := Sparse.sparse C (fun i => (C i - (C i)ᵀ).rank) (fun _ => le_rfl)
  exact T.cover M hF hL hi hd

#print axioms kernel_iff
#print axioms embed_eq
#print axioms lift_lattice
#print axioms cover_rank
end Cyclic.Sharp.Transfer.QuotSplit
