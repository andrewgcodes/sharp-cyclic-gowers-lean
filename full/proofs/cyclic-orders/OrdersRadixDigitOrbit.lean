import OrdersRadixSelectRows

/-! Recover every measured integer from a single periodic
orbit whenever the two labels agree and the remaining turns are
close. The comparison is restricted to the chosen physical event. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open NearFour.Exact.Pivot (signed signed_bound recombine)
variable {K L : ℕ} {x y : Point (ZMod p)}
variable {Λ : Type} {label : Point (ZMod p) → Λ}
open ArrayLift (Whole)
variable {f : Point (ZMod p) → Row H → ℝ} {c : Λ → Row H → ℝ}
variable {ε : ℝ} {T : Point (ZMod p) → Prop}
open ArrayLift (chainRate)
variable {ι : Type} {J D₀ A B₀ m : ℕ} {bits : ι → ℕ}


def Reliable.DigitOrbit (W : Reliable U C L K H axis T label f c)
    (A B₀ : ℕ) (offset : ι → Point (ZMod p)) : Prop :=
  ∃ d ≤ A*n^3, ∃ G : Model d, G.step = 3 ∧ G.Realized ∧ G.Rationality 1 ∧
    G.PresentationHeight 1 ∧ IntegerLaw G ∧ SignedAxes G ∧ profile G.w 4 A n ∧
    Fintype.card (Layer G.w 4) = 0 ∧
    ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)),
      ∃ g, G.Linear N g ∧ (∀ q : ℕ, 0 < q → q < N → ¬Nil.integral (G.pow g q)) ∧
        ∀ x y : ZMod N, G.dist (G.orbit g x) (G.orbit g y) ≤ eps (B₀*n) →
          ∀ i, let s := offset i + v x; let t := offset i + v y; T s → T t → label s = label t → W.readings.label s = W.readings.label t →
               CloseTurns (H:=H) f (eps ((U+11)*n)) s t → W.split.digits s = W.split.digits t

theorem Reliable.from_orbit (W : Reliable U C L K H axis T label f c)
    (hn : 1 ≤ n) {offset : ι → Point (ZMod p)}
    (h : OrbitTest A B₀ H axis T W.readings.label offset) : W.DigitOrbit A B₀ offset := by
  obtain ⟨d,hd,G,hg,hr,h₁,h₂,hi,hs,hp,ht,ho⟩ := h
  refine ⟨d,hd,G,hg,hr,h₁,h₂,hi,hs,hp,ht,?_⟩
  intro N _ v
  obtain ⟨g,hg',he,hh⟩ := ho N v
  refine ⟨g,hg',he,?_⟩
  intro x y hxy i
  dsimp only
  intro hx hy hl hq hf
  exact W.agree hn hx hy hl (hh x y hxy i hx hy hq) hf

#print axioms Reliable.from_orbit

end Cyclic.Orders.Joint.Radix
end
