import OrdersFibreGlue
import OrdersQuantDefs
import OrdersModelCube

/-! Quantitative geometric interfaces. Here k is the degree bound and
r=k-1 is the dimension of the padded domain. The metric in Distance
is always the quotient chain metric, multiplied by a controlled scalar. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue
set_option autoImplicit false

def Test (k : ℕ) {H : Type} [AddCommGroup H] (B : ℕ) (f : H → ℂ) : Prop :=
  ∃ d ≤ B, ∃ G : Nil.Model d, G.step = k ∧ G.ChartBound ((2:ℝ)^B) ∧
    ∃ g : H → Nil.Vec d, G.Polynomial g ∧ ∃ F, G.Decoder 1 ((2:ℝ)^B) F ∧
      ∀ x, F (g x) = f x

def Distance (k : ℕ) {p s : ℕ} [NeZero p] (B : ℕ) (ρ : DistFn p s) : Prop :=
  ∃ d ≤ B, ∃ G : Nil.Model d, G.step = k ∧ G.ChartBound ((2:ℝ)^B) ∧
    ∃ g : X p s → Nil.Vec d, G.Polynomial g ∧
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ (2:ℝ)^B ∧ ∀ x y, ρ x y = R * G.dist (g x) (g y)

def Descriptors (r : ℕ) : Prop :=
  ∃ c : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p d : ℕ} [Fact (Nat.Prime p)], P ≤ p → 1 ≤ d → ∀ h : d ≤ r,
    DescriptorAt (p := p) h (Distance (r+1) (t^c)) c t

def Cells (r : ℕ) : Prop :=
  ∃ a : ℕ, ∀ {p d B : ℕ} [Fact (Nat.Prime p)] {ε : ℝ},
    1 ≤ d → d ≤ r → 2 ≤ B → bit B ≤ ε →
    Partitions (p := p) (k := d+1) (Distance (r+1) B) ε (2^(B^a)) (2^(B^a))

def Pack (r : ℕ) : Prop :=
  ∃ e : ℕ, ∀ {p d B m : ℕ} [Fact (Nat.Prime p)], 1 ≤ d → d ≤ r → 2 ≤ B →
    0 < m → m ≤ B → ∀ q : List (Frame p (d+1) m), q.length+1 = 2^(d+1) →
    (∀ a ∈ q, Distance (r+1) B a.ρ) →
    ∃ ρ : DistFn p (d+1), Distance (r+1) (B^e) ρ ∧ ∀ x y, near (ρ x y) q x y

def RealizesAt (r : ℕ) : Prop :=
  ∃ e : ℕ, ∀ {p d B m : ℕ} [Fact (Nat.Prime p)] {L : ℝ},
    1 ≤ d → d ≤ r → 2 ≤ B → 0 < m → m ≤ B → 0 ≤ L → L ≤ (2:ℝ)^B →
    ∀ {G : X p (d+1) → ℝ}, unit G → arrays (Distance (r+1) B) m L G →
      RealTest (@Test (r+1)) (B^e) G

def Products (r : ℕ) : Prop :=
  ∃ c : ℕ, ∀ {p d B : ℕ} [Fact (Nat.Prime p)], d+1 < p →
    1 ≤ d → d ≤ r → 2 ≤ B → ∀ {G : X p (d+1) → ℝ} {F : ZMod p → ℂ},
    RealTest (@Test (r+1)) B G → unit G → Test (r+1) B F → Bdd F →
    ∀ (a : X p (d+1)) (b : Fin (copiesDiag (d+1)) → ZMod p),
      Test (r+1) (B^c) (fun x => (↑(diagonalProduct G a b x) : ℂ) * F x)

end Cyclic.Orders.Fibre
end
