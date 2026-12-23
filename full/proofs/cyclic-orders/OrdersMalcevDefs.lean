import OrdersPaperMetrics
import SharpControlWords

/-! External filtered groups. No polynomiality of multiplication in
coordinates is assumed. Continuity is needed only for extending a
rational polynomial identity off the integral grid. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped commutatorElement
set_option autoImplicit false
variable {H X I : Type} [Group H] {d : ℕ}

structure Frame (d : ℕ) (H : Type) [Group H] where
  step : ℕ
  w : Fin d → ℕ
  positive : ∀ i, 1 ≤ w i
  degree : ∀ i, w i ≤ step
  sorted : Monotone w
  layer : ℕ → Subgroup H
  decreasing : Antitone layer
  comm : ∀ {m n : ℕ} {x y : H}, x ∈ layer m → y ∈ layer n → ⁅x,y⁆ ∈ layer (m+n)
  axis : Fin d → Multiplicative ℝ →* H
  chart : Vec d ≃ H
  ordered : ∀ x, (List.ofFn fun i => axis i (Multiplicative.ofAdd (x i))).prod = chart x
  adapted : ∀ x n, chart x ∈ layer n ↔ ∀ i, w i < n → x i = 0
  lattice : Subgroup H
  integer : ∀ x, chart x ∈ lattice ↔ integral x
  continuous : Continuous (fun p : Vec d × Vec d => chart.symm (chart p.1 * chart p.2))

def Frame.op (P : Frame d H) (x y : Vec d) : Vec d := P.chart.symm (P.chart x * P.chart y)

structure Directions (X I : Type) where
  move : I → X → X
  wt : I → ℕ

namespace Directions
variable (T : Directions X I)

def cost (l : List I) := (l.map T.wt).sum

def shift (i : I) (f : X → H) : X → H := fun x => f (T.move i x) * (f x)⁻¹

def iter (f : X → H) : List I → X → H
  | [] => f
  | i::l => iter (T.shift i f) l

def diff (i : I) (f : X → ℝ) : X → ℝ := fun x => f (T.move i x) - f x

def diffs (f : X → ℝ) : List I → X → ℝ
  | [] => f
  | i::l => diffs (T.diff i f) l

def Poly (P : Frame d H) (n : ℕ) (f : X → H) :=
  ∀ (l : List I) (x : X), T.iter f l x ∈ P.layer (n+T.cost l)

def Degree (n : ℕ) (f : X → ℝ) :=
  ∀ (l : List I), n < T.cost l → ∀ x, T.diffs f l x = 0

end Directions

def axes (w : Fin d → ℕ) : Directions (Vec d × Vec d) (Bool × Fin d × ℝ) where
  move u p := if u.1 then (p.1 + axis u.2.1 u.2.2,p.2) else (p.1,p.2 + axis u.2.1 u.2.2)
  wt u := w u.2.1

def integers : Directions ℤ ℤ where
  move a x := x+a
  wt _ := 1

def Frame.Law (P : Frame d H) : Prop :=
  ∀ i, Cross P.w (P.w i) (fun x y => P.op x y i - (x i + y i))

end Cyclic.Orders.Nil.Malcev
end
