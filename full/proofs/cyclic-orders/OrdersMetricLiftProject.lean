import OrdersMetricLiftDifference

/-! Restore the eliminated periods only after the
integer evaluation, then read out the original value and all
new residues from the same extension equality. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}


theorem project_back {X : Surface j e B F U T} {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {π : Vec r →+ G} {P : Fin d → G} {g : Z →+ G}
    {ψ : Extended P →+ K} {W : Vec d →ₗ[ℝ] Z}
    (hW : ∀ w : NearFour.Anchor.Z d, g (W (NearFour.Anchor.realZ w)) = NearFour.Anchor.read P w)
    (Q : Chart X (ψ.comp (includeValue P)) (ψ.comp (step π P))
      (ψ.comp (liftCover P g)) R b)
    (hψ : ∀ {S : ℝ} {x : Extended P}, Close (ψ.comp (step π P)) S (ψ x) →
      Close (step π P) (S+(r+d)*(32*R)) x)
    (hr : 0 ≤ R) (hf : Carries (ψ.comp (includeValue P)) (ψ.comp (step π P)) U (e+7) R)
    (hn : 1 ≤ n) (x : ZMod p) (hx : Q.S x) (y z : ZMod p)
    (ho : (X.s x).own y = (X.s x).own z) (ht : B.tag y = B.tag z) :
    let v := form B (Q.c+Q.L (Q.Z x)) (B.Z y-B.Z z)
    let H : ℝ := Q.D*R+B.m*(11*R*2^b)+(r+d)*(32*R)
    ∃ w : Vec d, ‖w‖ ≤ H ∧ (∀ i, ∃ a : ℤ, w i + v.2 i = a) ∧
      Close π H ((Q.D*B.D) • (F x y-F x z) - g (v.1 + W v.2 + W w)) := by
  have hh := Q.difference hr hf hn x hx y z ho ht
  simp only [AddMonoidHom.comp_apply,← map_nsmul,← map_sub] at hh
  exact extract hW (hψ hh)

#print axioms project_back

end Cyclic.Orders.Joint.MetricWord
end
