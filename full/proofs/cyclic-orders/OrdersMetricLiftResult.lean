import OrdersMetricLiftProject

/-! A single matched chart gives both the main
value and the coordinate congruences on every eligible
difference. The error and the bound on the hidden lifts are
measured before applying the real readout. -/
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


variable {g : V →+ G}

def radius (r d m e b : ℕ) : ℝ :=
  2^b*2^(e+7) + m*(11*2^(e+7)*2^b) + (r+d)*(32*2^(e+7))

structure Matched (π : Vec r →+ G) (g : V →+ G) (X : Surface j e B F U T) (b d : ℕ) where
  D : ℕ
  lo : 1 ≤ D
  hi : D ≤ 2^b
  S : ZMod p → Prop
  active : ∀ x, S x → X.domain x
  pop : eps b ≤ pr S
  h : ℕ
  Z : ZMod p → Vec h
  lift : Lifts b Z
  c : Fin B.m → V × Vec d
  L : Vec h →ₗ[ℝ] (Fin B.m → V × Vec d)
  W : Vec d →ₗ[ℝ] V
  ok : ∀ x, S x → ∀ y z, (X.s x).own y = (X.s x).own z → B.tag y = B.tag z →
    let v := form B (c+L (Z x)) (B.Z y-B.Z z)
    let H := radius r d B.m e b
    ∃ w : Vec d, ‖w‖ ≤ H ∧ (∀ i, ∃ a : ℤ, w i + v.2 i = a) ∧
      Close π H ((D*B.D) • (F x y-F x z) - g (v.1 + W v.2 + W w))

theorem match_chart {π : Vec r →+ G} {P : Fin d → G}
    (X : Surface j e B F ⟨r,d,π,P⟩ T) (hn : 1 ≤ n) (hA : Scale.AffineAt u b p)
    (hd : B.m*(r+d) ≤ 2^(48*u)) (hu : 4*n ≤ 48*u) (hg : Function.Surjective g) :
    Nonempty (Matched π g X b d) := by
  let R : ℝ := 2^(e+7)
  have hr : 0 < R := by unfold R;positivity
  obtain ⟨K,hK,ψ,hψ,⟨hL⟩,back⟩ := eliminate (step π P) (R:=32*R) (by positivity)
  have hf : Carries (ψ.comp (includeValue P)) (ψ.comp (step π P)) ⟨r,d,π,P⟩ (e+7) R := by
    intro x hx
    obtain ⟨y,hy,he⟩ := push (π:=π) (P:=P) (n:=e+7) hx
    exact ⟨y,hy,congrArg ψ he⟩
  have hc : Function.Surjective (ψ.comp (liftCover P g)) :=
    hψ.comp (cover_onto P hg)
  obtain ⟨Q⟩ := chart X hn hA hd hu hr hL hf hc
  obtain ⟨W,hW⟩ := readout P hg
  have hback {S : ℝ} {x : Extended P} (he : Close (ψ.comp (step π P)) S (ψ x)) :
      Close (step π P) (S+(r+d)*(32*R)) x := by
    simpa only [Module.finrank_prod,Vec,Module.finrank_pi,Fintype.card_fin,Nat.cast_add] using back he
  refine ⟨⟨Q.D,Q.lo,Q.hi,Q.S,Q.active,Q.pop,Q.h,Q.Z,Q.lift,Q.c,Q.L,W,?_⟩⟩
  intro x hx y z ho ht
  obtain ⟨w,hw,he,hh⟩ := project_back hW Q hback hr.le hf hn x hx y z ho ht
  have hlim : Q.D*R+B.m*(11*R*2^b)+(r+d)*(32*R) ≤ radius r d B.m e b := by
    unfold radius
    have hD : (Q.D:ℝ) ≤ 2^b := by exact_mod_cast Q.hi
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hD hr.le) le_rfl) le_rfl
  exact ⟨w,hw.trans hlim,he,hh.mono hlim⟩

#print axioms match_chart

end Cyclic.Orders.Joint.MetricWord
end
