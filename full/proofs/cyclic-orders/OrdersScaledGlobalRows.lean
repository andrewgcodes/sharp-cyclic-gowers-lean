import OrdersScaledPeriodChart

/-! The discrepancy from an affine lift has one
joint palette of bounded size. Its defect need not be small at
points outside the set of agreement. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Sharp
open Cube (pr pr_mono)
open NearFour.Metric (Close balls)
open NearFour.Slope (Quad alt4)
open NearFour (Vec)
open Coefficients (chain lines)
open Ordered (Idx Row)
open Response (Point)
open Response.Return.Anchored.Plan.Packet (point)
open Response.TripleSlope (turn companion on_line)
open Response.Refine (Chosen shadow)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p d n m v k l r b a : ℕ} [NeZero p]
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {D : Point (ZMod p) → Prop} {i : Fin 3} {f : ZMod p → ZMod p → G}
open Walks (Palette)
open NearFour (Lifts)
variable {A C : ℕ} {Z : Type} [AddCommGroup Z] [Module ℝ Z]
variable {φ : ZMod p → G} {cover : Z →+ G} {Y : ZMod p → Vec r} {q : ℕ}

section
def miss (q : ℕ) (φ : ZMod p → G) (cover : Z →+ G) (c : Z)
    (L : Vec r →ₗ[ℝ] Z) (Y : ZMod p → Vec r) (x : ZMod p) :=
  q • φ x - cover (c + L (Y x))

lemma as_near {x : G} (h : Close π (2^m) x) (hn : 1 ≤ n) :
    (rangeBalls π m).near n x := (rangeBalls π m).mono hn (unit_ball h)

theorem errors (hφ : Palette n (rangeBalls π m) φ)
    (hY : Lifts b Y) (c : Z) (L : Vec r →ₗ[ℝ] Z) (hq : q ≤ 2^b)
    (hn : 1 ≤ n) (hA : b+(m+n) ≤ A) :
    Palette (n+b) (rangeBalls π A) (miss q φ cover c L Y) := by
  obtain ⟨P,hP⟩ := hφ
  obtain ⟨U,hU⟩ := NearFour.GraphLift.ordered_regular.mp hY.regular
  have hσ : Fintype.card (Idx n × Idx b) = 2^(n+b) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hσ
  refine ⟨fun t => q • P (σ.symm t).1 - cover (c+L (U (σ.symm t).2)),?_⟩
  intro x y
  obtain ⟨i,hi⟩ := hP x y
  obtain ⟨j,hj⟩ := hU x y
  refine ⟨σ (i,j),?_⟩
  simp only [Equiv.symm_apply_apply]
  have hh := (from_palette hi).nsmul q
  apply as_near _ (by omega)
  have he : (q : ℝ)*2^(m+n) ≤ 2^A := by
    apply (mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ 2^b by exact_mod_cast hq)
      (by positivity : 0 ≤ (2:ℝ)^(m+n))).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hA
  convert hh.mono he using 1
  simp only [miss,← hj,smul_add,smul_sub,map_add,map_sub]
  abel

#print axioms errors
end

/-! A common small palette of defects and agreement
on one popular subset imply an affine description on the entire
cyclic group after a short tag correction. -/
section
structure Global (π : E →+ G) (cover : Z →+ G) (φ : ZMod p → G) (n m : ℕ) where
  q : ℕ
  r : ℕ
  Y : ZMod p → Vec r
  L : Vec r →ₗ[ℝ] Z
  u : ZMod p → Idx n
  T : Idx n → G
  lo : 1 ≤ q
  hi : q ≤ 2^n
  lift : Lifts n Y
  ok : ∀ x, Close π (2^m) (q • φ x - cover (L (Y x)) - T (u x))

theorem extend (hφ : Palette n (rangeBalls π m) φ)
    (h : Local π cover φ b l) (hn : 1 ≤ n) (hl : b+(m+n) ≤ l) :
    Nonempty (Global π cover φ (10*(n+b)) (l+10*(n+b))) := by
  obtain ⟨S,q,r,Y,c,L,hS,hq,hq',hY,hh⟩ := h
  let g := miss q φ cover c L Y
  have hμ : eps (n+b) ≤ pr (fun x => (rangeBalls π l).near (n+b) (g x)) :=
    (eps_le (Nat.le_add_left _ _)).trans
      (hS.trans (pr_mono fun x hx => as_near (hh x hx) (by omega)))
  obtain ⟨T,hT⟩ := errors (cover:=cover) hφ hY c L hq' hn hl
  obtain ⟨P,hP⟩ := (Coefficients.bounds (rangeBalls π l)).atom
    (show 1 ≤ n+b by omega) g T hT hμ
  choose i hi using hP
  have hb : b ≤ 10*(n+b) := by omega
  refine ⟨⟨q,r,Y,L,i,fun k => cover c + P k,hq,
    hq'.trans (Nat.pow_le_pow_right (by decide) hb),hY.mono hb,?_⟩⟩
  intro x
  convert from_palette (hi x) using 1
  unfold g miss
  rw [map_add]
  abel

theorem global_lift (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
        {d m : ℕ}, d ≤ 2^(A*n) →
      ∀ (π : Vec d →+ G) (cover : Z →+ G), Function.Surjective cover →
      ∀ (φ : ZMod p → G), Palette n (rangeBalls π m) φ →
        Nonempty (Global π cover φ (10*(n+C*n)) ((m+n+1+C*n)+10*(n+C*n))) := by
  obtain ⟨C,hC,h⟩ := chart A
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp G Z _ _ _ d m hd π cover hc φ hf
  exact extend hf (hR hp hd π cover hc φ hf) (by omega) (by omega)

#print axioms extend
#print axioms global_lift
end

end Cyclic.Orders.Joint.ScaledPair
end
