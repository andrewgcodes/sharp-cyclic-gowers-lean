import OrdersTallHalve
import OrdersDenomExactFour

/-! The actual row and column rank budget and
ordinary density use the label exponent. Only the formal
test box and moderate coordinates use the larger word
exponent. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable [Scale] {p r s r' s' d m n A B C t : ℕ}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    {D : ZMod p × ZMod p → Prop}


structure Normal (A t : ℕ) [NeZero p] (D : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s)
    (f : ZMod p → ZMod p → Vec d) : Prop where
  density : eps (A*t^labelExp) ≤ pr D
  left : Lifts (A*t^labelExp) Z
  right : Lifts (A*t^labelExp) Y
  size : d ≤ A*t^wordExp
  bound : ∀ a x, D (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^wordExp)
  congr : ∀ a x, D (a,x) → ∀ i, ∃ m : ℤ, f a x i - (Q i).eval (Z a) (Y x) = m
  rows : ∀ a, LineRank (A*t^labelExp) (fun x => D (a,x)) (f a)
  cols : ∀ x, LineRank (A*t^labelExp) (fun a => D (a,x)) (fun a => f a x)
  freimanZ : Freiman (fun a => ∃ x, D (a,x)) Z
  freimanY : Freiman (fun x => ∃ a, D (a,x)) Y

def Resolved (A t : ℕ) (S : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d) :=
  ∃ (q : ℕ) (T : Finset (Fin d → ℤ)), 1 ≤ q ∧ q ≤ 2^(A*t^labelExp) ∧
    2^(t^wordExp*d) ≤ 2^(A*t^entropyExp)*T.card ∧ (∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(t^wordExp+1)) ∧
    ∀ v ∈ T, ∃ P : BiAffine r s, ∀ a x, S (a,x) → ∃ z : ℤ, z.natAbs ≤ 2^(A*t^wordExp) ∧
      (q:ℝ)*(∑ i, (v i:ℝ) * f a x i) = P.eval (Z a) (Y x) + z

def Resolve : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {r s d : ℕ} (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d),
      Normal A t D Z Y Q f →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*t^labelExp) ≤ pr S ∧
      ∃ r' s' : ℕ, ∃ (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
        Lifts (C*t^labelExp) Z' ∧ Lifts (C*t^labelExp) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
        Resolved C t S Z' Y' f

def Ready (A t : ℕ) (S : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d) : Prop :=
  ∃ T : Finset (Fin d → ℤ), 2^(t^wordExp*d) ≤ 2^(A*t^entropyExp)*T.card ∧
    (∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(t^wordExp+1)) ∧
    ∀ v ∈ T, ∃ B L : BiAffine r s, LocalIntegral (A*t^wordExp) S Z Y B ∧
      ∀ a x, S (a,x) →
        |L.eval (Z a) (Y x)| ≤ (2:ℝ)^(A*t^wordExp) ∧
        ∃ z : ℤ, (∑ i, (v i:ℝ)*f a x i) - B.eval (Z a) (Y x) - L.eval (Z a) (Y x) = z

lemma Ready.enlarge {f : ZMod p → ZMod p → Vec d} (h : Ready A t D Z Y f)
    (hab : A ≤ B) : Ready B t D Z Y f := by
  obtain ⟨T,hc,hw,he⟩ := h
  refine ⟨T,hc.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab))),hw,?_⟩
  intro v hv
  obtain ⟨P,Q,hl,hr⟩ := he v hv
  have hs : eps (B*t^wordExp) ≤ eps (A*t^wordExp) := eps_le (Nat.mul_le_mul_right _ hab)
  refine ⟨P,Q,⟨?_,?_⟩,fun a x hx => ⟨(hr a x hx).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hab)),(hr a x hx).2⟩⟩
  · exact fun a b x ha hb hx hh => hl.1 a b x ha hb hx (hh.trans hs)
  exact fun a x y ha hx hy hh => hl.2 a x y ha hx hy (hh.trans hs)

lemma Resolved.enlarge {f : ZMod p → ZMod p → Vec d} (h : Resolved A t D Z Y f)
    (hab : A ≤ B) : Resolved B t D Z Y f := by
  obtain ⟨a,T,hp,hq,hc,hw,he⟩ := h
  refine ⟨a,T,hp,hq.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab)),
    hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ hab))),hw,?_⟩
  intro v hv
  obtain ⟨P,hP⟩ := he v hv
  refine ⟨P,?_⟩
  intro a x hx
  obtain ⟨z,hz,h⟩ := hP a x hx
  exact ⟨z,hz.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab)),h⟩

#print axioms Ready.enlarge
#print axioms Resolved.enlarge

end Cyclic.Orders.Joint.Tall
end
