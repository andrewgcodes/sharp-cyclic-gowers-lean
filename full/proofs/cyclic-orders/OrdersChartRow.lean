import OrdersScaleTranspose

/-! Freeze a multiplier after testing the per-row homomorphism.
Its intercept depends only on the coarse representative. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Rectify (Within Long Admissible)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Cyclic.Orders.Joint.Plane (Both represents slant diff)
open Catalogue (Edge Pair Index rate)
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)
open Rectify (Sample base)
open Catalogue (narrow)

def discrepancy (ref : Coeff r → ZMod p) (F : ZMod p → Coeff r →+ G)
    (g : Coeff r →+ (Fin r → G)) (s : ZMod p) :=
  (slant A.coarse ref F s).comp A.trim - (A.read ref s).comp g

def remaining (F : ZMod p → Coeff r →+ G) (g : Coeff r →+ (Fin r → G)) (s : ZMod p) :=
  A.pack (F s) - Joint.Scale.transpose g (A.fine s)

lemma error_row (ref : Coeff r → ZMod p) (F : ZMod p → Coeff r →+ G)
    (g : Coeff r →+ (Fin r → G)) (s : ZMod p) :
    columns (A.discrepancy ref F g s) =
      A.remaining F g s - A.remaining F g (ref (A.coarse s)) := by
  rw [discrepancy,Joint.Scale.columns_sub,remaining,remaining,sub_sub_sub_comm]
  have h : columns ((A.read ref s).comp g) =
      Joint.Scale.transpose g (A.fine s - A.fine (ref (A.coarse s))) := rfl
  rw [h,map_sub]
  rfl

variable {α : ℝ} {M : ℕ}

theorem choose_scale (g : Coeff r →+ (Fin r → G))
    (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hJ : 1 ≤ J) (hk : J+1 ≤ K)
    (h : Long π L) (hR : 0 ≤ R) (hM : 1 ≤ M)
    (hL : (((M*M)*J:ℕ):ℝ)^4*(4*(M*R+M*R)) ≤ L)
    (hD : 3*((((M*M)*J:ℕ):ℝ)^3*(M*R+M*R)) ≤ L)
    (hp : 3*rate J ≤ α) (he : α ≤ pr (fun s => D s ∧
      α ≤ pr (fun z : Sample (narrow (shifts K C A.axis)) =>
        Admissible π M R (A.discrepancy ref F g s (base z))))) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ boxOrder M J ∧
    ∃ a : Coeff r →+ (Fin r → G), ∃ b : Coeff r → Fin r → G,
      α ≤ (boxOrder M J:ℝ) * pr (fun s => D s ∧
        Close (bundle π A.weight) (boxPrice M J r R)
          (q • A.pack (F s) - (a (A.fine s) + b (A.coarse s)))) := by
  have hq : 1 ≤ boxOrder M J :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos hM hM) hJ)
  let w := fun s => A.remaining F g s - A.remaining F g (ref (A.coarse s))
  have hw : α ≤ pr (fun s => D s ∧
      Admissible (bundle π A.weight) (boxOrder M J) (boxPrice M J r R) (w s)) := by
    apply he.trans
    apply Cube.pr_mono
    intro s hs
    refine ⟨hs.1,?_⟩
    rw [show w s = _ from (A.error_row ref F g s).symm]
    exact A.box_estimate hK hC hr hJ hk h hR hM hL hD _ (hp.trans hs.2)
  obtain ⟨q,h₁,h₂,h₃⟩ := Cells.single hq D w hw
  refine ⟨q,h₁,h₂,q • Joint.Scale.transpose g,fun u => q • A.remaining F g (ref u),?_⟩
  apply h₃.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Cube.pr_mono
  intro s hs
  refine ⟨hs.1,?_⟩
  have hh := hs.2
  unfold w remaining at hh
  simp only [smul_sub] at hh
  simp only [remaining,AddMonoidHom.smul_apply,smul_sub,← sub_sub]
  exact hh

#print axioms choose_scale
end Data
end Cyclic.Orders.Joint.Chart
end
