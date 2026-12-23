import OrdersAgreementDefs
import OrdersDescentLift
import OrdersBinExpansion
import OrdersBinDrop

/-! Ordinary multivariate polynomials with the total degree grading. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

def flat (b k : ℕ) : Model b where
  step := k+1
  w _ := 1
  positive _ := le_rfl
  degree _ := by omega
  sorted := monotone_const
  mul := (· + ·)
  assoc := add_assoc
  ordered _ _ _ := rfl
  law _ := by simp only [Pi.add_apply,sub_self];exact .zero
  mul_integral := by
    intro x y hx hy i
    obtain ⟨s,hs⟩ := hx i
    obtain ⟨t,ht⟩ := hy i
    exact ⟨s+t,by simp [hs,ht]⟩

def graded (G : Model d) : Grading (Vec d) where
  deg := Bin.Form G
  const := Bin.Form.const
  mono := Bin.Form.mono
  add := Bin.Form.add
  mul := Bin.Form.mul

abbrev poly (b : ℕ) := graded (flat b 0)
abbrev I (b : ℕ) := Fin b → ℤ
abbrev A (b : ℕ) := Fin b → ℕ
def atZ (z : I b) : Vec b := fun i => z i
def atN (n : A b) : Vec b := fun i => n i
def intOf (n : A b) : I b := fun i => n i
def wt (n : A b) := ∑ i, n i

lemma atZ_int (n : A b) : atZ (intOf n) = atN n := by ext; simp [atZ,intOf,atN]

lemma sub_form {X : Type} (D : Grading X) {p : X → Vec d}
    (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) {f} (hf : Bin.Form G k f) :
    D.deg k (fun x => f (p x)) := by
  induction hf with
  | const r => exact D.const r
  | add _ _ ih ig => exact D.add ih ig
  | var i _ ih => exact D.mul (hp i) ih
  | mono h _ ih => exact D.mono h ih

lemma sub_poly {X : Type} (D : Grading X) {p : X → Vec b}
    (hp : ∀ i, D.deg 1 (fun x => p x i)) {f} (hf : (poly b).deg k f) :
    D.deg k (fun x => f (p x)) :=
  sub_form D (G := flat b 0) (p := p) hp hf

lemma coord (i : Fin b) : (poly b).deg 1 (fun x => x i) :=
  Bin.Form.variable_at _ i

lemma mon_deg (n : A b) : (poly b).deg (wt n) (Bin.mon n) := by
  have h := Bin.Form.monomial (flat b 0) n
  rw [show Bin.weight (flat b 0).w n = wt n by simp [flat,Bin.weight,wt]] at h
  exact h

def Reg (G : Model d) (f : Vec b → Vec d) :=
  ∀ i, (poly b).deg (G.w i) (fun x => f x i)

variable {f g : Vec b → Vec d}

lemma Reg.mul (hf : Reg G f) (hg : Reg G g) : Reg G (fun x => G.mul (f x) (g x)) :=
  PolynomialOps.prod (poly b) (G := G) (p := f) (q := g) hf hg

lemma Reg.inv (hf : Reg G f) : Reg G (fun x => G.inv (f x)) :=
  PolynomialOps.inv (poly b) (G := G) (p := f) hf

lemma Reg.cube (hf : Reg G f) (x : I b) (h : Fin a → I b) :
    G.Cube (fun u => f (atZ (affine x h u))) := by
  refine (G.cube_iff _).mpr (fun i => sub_poly (Coord.BoolPoly.grading a)
    (p := fun u => atZ (affine x h u)) ?_ (hf i))
  intro j
  simpa only [Coord.BoolPoly.grading,affine,Pi.add_apply,Finset.sum_apply,atZ] using
    Coord.BoolPoly.affine_poly (x j) (fun l => h l j)

lemma Reg.line (hf : Reg G f) (x n : I b) :
    G.Curve (fun t : ℤ => f (atZ (x+t • n))) := by
  have ht : curveGrading.deg 1 (fun t : ℤ => (t : ℝ)) :=
    ⟨_root_.Polynomial.X, by simp, by simp⟩
  refine fun i => sub_poly curveGrading (p := fun t : ℤ => atZ (x+t • n)) ?_ (hf i)
  intro j
  simpa [atZ,mul_comm (n j : ℝ)] using curveGrading.add
    (curveGrading.const (x j)) (curveGrading.scale (n j) ht)

end Cyclic.Orders.Agreement.Multi
end
