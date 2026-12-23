import OrdersControlReweightModel
import OrdersUnitsBCH
import OrdersShortLie

/-!
# Changing a rational filtration without changing the lattice

The finite products used for interpolation are themselves ordered
models, so Lie subalgebra closure supplies the needed multiplication
law in every dimension. No change of the underlying lattice is made.
-/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d : ℕ}

theorem reweight : Reweight :=
  Reweight.realize (@fun _ J _ h _ _ hx hy => J.logMul_mem h hx hy)

theorem Model.reweight (G : Model d) (P : ℕ → Submodule ℚ (VecQ d)) (s : ℕ)
    (hP : Antitone P) (hend : P (s+1) = ⊥) (hm : ∀ i, G.layerQ i ≤ P i)
    (hc : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, G.bracketQ x y ∈ P (i+j)) :
    ∃ H : Model d, H.step = s ∧ ∃ π : G.Hom H, Continuous π.toFun ∧
      Function.Bijective π.toFun ∧ (∀ x, integral (π.toFun x) ↔ integral x) ∧
      ∀ i x, H.level i (π.toFun x) ↔ G.log x ∈ realSpace (P i) :=
  Nil.reweight G P s hP hend hm hc

theorem Model.reweight_of_comm (G : Model d) (P : ℕ → Submodule ℚ (VecQ d)) (s : ℕ)
    (hP : Antitone P) (hend : P (s+1) = ⊥) (hm : ∀ i, G.layerQ i ≤ P i)
    (hi : ∀ i, G.ideal (P i)) (hc : ∀ i j, G.CommInto (P i) (P j) (P (i+j))) :
    ∃ H : Model d, H.step = s ∧ ∃ π : G.Hom H, Continuous π.toFun ∧
      Function.Bijective π.toFun ∧ (∀ x, integral (π.toFun x) ↔ integral x) ∧
      ∀ i x, H.level i (π.toFun x) ↔ G.log x ∈ realSpace (P i) :=
  G.reweight P s hP hend hm fun i j _ hx _ hy => (hc i j).bracketQ (hi _) hx hy

#print axioms reweight
#print axioms Model.reweight
#print axioms Model.reweight_of_comm
end Cyclic.Orders.Nil
