import SharpControlDefs

/-!
# Lifting a finite family to the new lattice

No use is made of period preservation on the cover. A filtered
homomorphism on the real groups maps *exact* cubes to exact cubes,
so composition is legitimate after lifting along the integers. The
finite family enters only when taking a common Lipschitz bound.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {d e a D p : ℕ} {G : Model d} {J : Model e}
  {φ : Vec d → Vec e} {L : ℝ}

/-- Filtered homomorphism on the real covers. It need not descend to a
map between the original lattices. -/
structure Filtered (G : Model d) (J : Model e) (φ : Vec d → Vec e) : Prop where
  mul : ∀ x y, φ (G.mul x y) = J.mul (φ x) (φ y)
  level : ∀ n x, G.level n x → J.level n (φ x)

namespace Filtered
variable (h : Filtered G J φ)
include h

lemma zero : φ 0 = 0 := J.level_four (h.level _ _ (G.level_zero 4))

lemma inv (x : Vec d) : φ (G.inv x) = J.inv (φ x) := by
  symm
  apply J.inv_unique
  rw [← h.mul,G.mul_inv,h.zero]

lemma cube {c : Vertex a → Vec d} (hc : G.Cube c) :
    J.Cube (fun v => φ (c v)) := by
  induction hc with
  | basic s t hd hx =>
    convert Model.Cube.basic s t hd (h.level _ _ hx) using 1
    funext v
    simp only [Model.face,apply_ite φ,h.zero]
  | mul _ _ ih ig => simpa only [h.mul] using ih.mul ig
  | inv _ ih => simpa only [h.inv] using ih.inv

lemma curve {u : ℤ → Vec d} (hu : G.Curve u) :
    J.Polynomial (fun k => φ (u k)) :=
  fun _ x hs => ⟨_,h.cube (hu.cube x hs),fun _ => .refl _⟩

end Filtered

namespace Source
variable {s : Source}

/-- An embedding with a Lipschitz readout on its image provides the
integer-curve realization, by nonexpanding disc projection and extension. -/
lemma cover_of_map (hi : s.G.Invariant s.F) (hb : ∀ x, ‖s.F x‖ ≤ 1)
    (he : e ≤ D) (hr : J.Rationality 2) (hp : J.PresentationHeight 2)
    {ψ : Vec s.d → Vec e}
    (hψ : ∀ u : ℤ → Vec s.d, s.G.Curve u → J.Polynomial (fun k => ψ (u k)))
    (hL : 0 ≤ L) (hl : ∀ x y, ‖s.F x - s.F y‖ ≤ L * J.dist (ψ x) (ψ y)) :
    s.Cover D := by
  obtain ⟨F,hF,hf⟩ := J.extend_decoder ψ s.F hL hb hl
  refine ⟨hi,e,he,J,hr,hp,_,by positivity,F,hF,fun u hu => ?_⟩
  obtain ⟨v,hv,heq⟩ := (hψ u hu).lift
  exact ⟨v,hv,fun k => (hF.eq (heq k)).trans (hf (u k))⟩

lemma cover_of_filtered (hi : s.G.Invariant s.F) (hb : ∀ x, ‖s.F x‖ ≤ 1)
    (he : e ≤ D) (hr : J.Rationality 2) (hp : J.PresentationHeight 2)
    {ψ : Vec s.d → Vec e} (hψ : Filtered s.G J ψ)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖s.F x - s.F y‖ ≤ L * J.dist (ψ x) (ψ y)) :
    s.Cover D := cover_of_map hi hb he hr hp (fun _ => hψ.curve) hL hl

lemma Cover.bound (h : s.Cover D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec s.d),
      s.G.Polynomial u → Lifted D L (fun x => s.F (u x)) := by
  obtain ⟨hi,d,hd,H,hr,hp,L,hl,F,hF,hc⟩ := h
  refine ⟨L,hl,?_⟩
  intro p _ u hu
  obtain ⟨q,hq,hqu⟩ := hu.lift_zmod
  obtain ⟨v,hv,he⟩ := hc q hq
  refine ⟨d,hd,H,hr,hp,v,hv,F,hF,fun x => ?_⟩
  have hx := hqu x.val
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hx
  exact (he _).trans (hi.eq hx)

end Source

lemma Lifted.mono {g : ZMod p → ℂ} {L' : ℝ} (h : Lifted D L g) (hl : L ≤ L') :
    Lifted D L' g := by
  obtain ⟨d,hd,H,hr,hp,v,hv,F,hF,he⟩ := h
  refine ⟨d,hd,H,hr,hp,v,hv,F,⟨hF.1,fun x y => ?_⟩,he⟩
  exact (hF.2 x y).trans (mul_le_mul_of_nonneg_right hl (H.dist_nonneg _ _))

lemma uniform {S : Finset Source} (h : ∀ s ∈ S, s.Cover D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ S, ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec s.d),
      s.G.Polynomial u → Lifted D L (fun x => s.F (u x)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | insert a S ha ih =>
    obtain ⟨L,hl,hL⟩ := ih (fun s hs => h s (Finset.mem_insert_of_mem hs))
    obtain ⟨K,_,hK⟩ := (h a (Finset.mem_insert_self _ _)).bound
    refine ⟨max L K,hl.trans (le_max_left _ _),?_⟩
    intro s hs p _ u hu
    rcases Finset.mem_insert.mp hs with e|e
    · subst s
      exact (hK u hu).mono (le_max_right _ _)
    exact (hL s e u hu).mono (le_max_left _ _)

theorem prime_of_finite (h : FinitePrime) : Prime := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n hn => ?_⟩
  obtain ⟨S,P,hS,hp⟩ := hC n hn
  obtain ⟨L,hl,hL⟩ := uniform hS
  refine ⟨L,P,hl,?_⟩
  intro p _ hprime hP f hf hu
  obtain ⟨s,hs,u,hpoly,he⟩ := hp p hprime hP f hf hu
  exact ⟨_,hL s hs u hpoly,he⟩

#print axioms Filtered.curve
#print axioms Source.cover_of_filtered
#print axioms Source.Cover.bound
#print axioms prime_of_finite
end Cyclic.Sharp.Transfer
