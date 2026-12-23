import OrdersFlagDefs
import OrdersModelBase

noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r d : ℕ}

/-- A whole family of small polynomial orbits with one joint readout.
All cyclic translates are included, so the common translation can be
chosen after obtaining the Fourier mass estimate. -/
def Observation (k B R n : ℕ) (f : ZMod p → ℂ) : Prop :=
  ∀ a : ZMod p, ∃ b ≤ R, ∃ (d : Fin b → ℕ) (G : ∀ i, Nil.Model (d i))
    (g : ∀ i, ℤ → Nil.Vec (d i)),
    (∀ i, d i ≤ B ∧ (G i).step ≤ k ∧ (G i).PresentationHeight B ∧
        (G i).Rationality B ∧ (G i).Curve (g i)) ∧
    ∀ (x y : ZMod p) (δ : ℝ), 0 ≤ δ →
      (∀ i, (G i).dist (g i x.val) (g i y.val) ≤ δ) →
      ‖f (x+a) - f (y+a)‖ ≤ (2:ℝ)^n * δ

abbrev Form (r m : ℕ) := MultilinearMap ℝ (fun _ : Fin (r+1) => Vec m) ℝ

def rounded (U : Fin m → ZMod p) (L : Vec m →ₗ[ℝ] ℝ) : ZMod p :=
  ∑ i, round (L (Pi.single i 1)) • U i

structure Ordinary [NeZero p] (n : ℕ) (U : Fin m → ZMod p) (Z : ZMod p → Vec m)
    (y : X p r → Fin r → Vec m) (P : Form r m)
    (L : X p r → Vec m →ₗ[ℝ] ℝ) (E : X p r → Prop) : Prop where
  lifts : Lifts n Z
  char : ∀ x, Congruent U x (Z x)
  integer : ∀ h i, Nil.integral (y h i - Z (h i))
  bound : ∀ h i, ‖y h i - Z (h i)‖ ≤ (2:ℝ)^n
  card : (Cube.values (fun z : X p r × Fin r => y z.1 z.2 - Z (z.1 z.2))).card ≤ 2^n
  popular : eps n ≤ Cube.pr E
  diff : ∀ h, E h → ∃ c : ℝ, ∀ x : Vec m,
    (∑ w : Word r, (-1:ℝ)^(r-w.card) * P (fun _ => x + ∑ i ∈ w, y h i)) = c + L h x

def ProjectGraph (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p → d ≤ A*t^(r+1) →
    ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
      {Z : ZMod p → Vec m} {T : Tensor r m} {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p},
      Bdd f → Packet (A*t^2) f γ χ Z T s E ξ →
      ∃ (k e : ℕ) (U : Fin k → ZMod p) (Y : ZMod p → Vec k) (y : X p r → Fin r → Vec k)
        (P : Form r k) (L : X p r → Vec k →ₗ[ℝ] ℝ) (F : X p r → Prop) (V : Fin e → ZMod p),
        e ≤ C*t^(2*r) ∧ Ordinary (C*t^2) U Y y P L F ∧
        ∀ h, F h → eps (C*t^2) ≤ ‖hat (der f h) (ξ h)‖ ∧
          InBox V (C*t^2) (ξ h - rounded U (L h))

end Cyclic.Orders.Flag
end
