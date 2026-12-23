import OrdersRadixHighMean

/-! Split a cube in a product into two independently
parameterized cubes. Each vertex has the same set of active
directions in the two components. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {I J : Type} [AddCommGroup I] [AddCommGroup J]


def zipParams (a : Params k I) (b : Params k J) : Params k (I × J) :=
  (fun i => (a.1 i,b.1 i),(a.2,b.2))

def zipEquiv (I J : Type) (k : ℕ) : Params k I × Params k J ≃ Params k (I × J) where
  toFun p := (fun i => (p.1.1 i,p.2.1 i),(p.1.2,p.2.2))
  invFun q := ((fun i => (q.1 i).1,q.2.1),(fun i => (q.1 i).2,q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma zip_slot (a : Params k I) (b : Params k J) (w : Word k) :
    slot w (zipParams a b) = (slot w a,slot w b) := by
  apply Prod.ext
  · simp only [slot,vertex,zipParams,Prod.fst_add,Prod.fst_sum]
  simp only [slot,vertex,zipParams,Prod.snd_add,Prod.snd_sum]

theorem mixed_split [Fintype I] [Fintype J] (k : ℕ) (f : I × J → ℂ) :
    mixed (fun _ : Word k => f) =
      𝔼 a : Params k I, 𝔼 b : Params k J,
        ∏ w : Word k, twist w.card (f (slot w a,slot w b)) := by
  let g : Params k (I × J) → ℂ := fun t => cube (fun _ => f) t.1 t.2
  have he : mixed (fun _ : Word k => f) = 𝔼 t, g t := (Gowers.expect_prod g).symm
  rw [he,← Fintype.expect_equiv (zipEquiv I J k) (fun t => g (zipEquiv I J k t)) g
    (fun _ => rfl),Gowers.expect_prod]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  change (∏ w : Word k, twist w.card (f (slot w (zipParams a b)))) = _
  simp only [zip_slot]

#print axioms zip_slot
#print axioms mixed_split

end Cyclic.Orders.Joint.Radix
end
