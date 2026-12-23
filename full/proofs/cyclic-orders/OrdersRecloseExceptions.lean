import OrdersRecloseLabels

/-! Charge a label only when its first discrepancy
has a large image. The other discrepancy and the full table
difference are fixed before the first label varies. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Gowers
open NearFour.Exact (center center_circle center_unique chi_center_le)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {D : ZMod p → Prop} {S : Finset (ZMod p)}
open NearFour (Vec)
open NearFour.Exact.KernelGrid (cast)
open Capacity (offsets offsets_card in_offsets)
open Coord (integral)
variable {V : Type} [AddCommGroup V] {X : Type} {j r s m : ℕ} {Z : Finset V}


open Denom.Exact (ev)

def residues (U : Set X) (f : X → Fin r → ZMod p) (z : Fin r → ℤ) :=
  univ.filter fun a => ∃ x ∈ U, ev (f x) z = a

def exception (n : ℕ) (Z : Finset V) (U : Set X)
    (f : X → Fin r → ZMod p) (g : X → Fin s → ZMod p)
    (W : Submodule ℝ (Vec r)) (α : X → V → ℝ) (v : ZMod p × ZMod p) :=
  ∃ t : Labels r s n Z, cast r t.1.val ∉ W ∧
    screen U (fun x => ev (f x) t.1.val)
      (fun x y => center (ev (g x) t.2.1.val * y) + α x t.2.2.val) v

lemma exceptional_mass (hz : Z.card ≤ 2^j) (U : Set X)
    (f : X → Fin r → ZMod p) (g : X → Fin s → ZMod p)
    (W : Submodule ℝ (Vec r)) (α : X → V → ℝ)
    (hs : ∀ z ∈ offsets r n, cast r z ∉ W →
      2^(labelCost r s n j+m+2) ≤ (residues U f z).card) :
    pr (exception n Z U f g W α) ≤ eps m := by
  apply family_rare (U:=U) (label_count (r:=r) (s:=s) (n:=n) hz)
    (fun t => residues U f t.1.val) (fun t x => ev (f x) t.1.val)
    (fun t x y => center (ev (g x) t.2.1.val * y) + α x t.2.2.val)
  · exact fun _ _ h => (mem_filter.mp h).2
  rintro _ ⟨t,ht,h⟩
  exact ⟨t,hs _ t.1.property ht,h⟩

omit [NeZero p] in
theorem outside_exception (U : Set X)
    (f : X → Fin r → ZMod p) (g : X → Fin s → ZMod p)
    (W : Submodule ℝ (Vec r)) (α : X → V → ℝ)
    {v : ZMod p × ZMod p} (h : ¬exception n Z U f g W α v)
    {z : Fin r → ℤ} {z' : Fin s → ℤ} {w : V}
    (hz : z ∈ offsets r n) (hz' : z' ∈ offsets s n) (hw : w ∈ diffs Z)
    (ha : ∀ x ∈ U, ∃ m : ℤ,
      |center (ev (f x) z * v.1) + center (ev (g x) z' * v.2) + α x w - m| ≤ 1/64) :
    cast r z ∈ W := by
  by_contra hn
  apply h
  refine ⟨(⟨z,hz⟩,⟨z',hz'⟩,⟨w,hw⟩),hn,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := ha x hx
  exact ⟨m,by rw [add_assoc] at hm; exact hm⟩

#print axioms exceptional_mass
#print axioms outside_exception

end Cyclic.Orders.Joint.Reclose
end
