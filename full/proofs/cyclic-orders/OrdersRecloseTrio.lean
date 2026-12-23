import OrdersRecloseExtension

/-! Stack just the three dependent lists of
frequencies. The tested vectors may have any integral
coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
open Sharp (eps)

open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast)
variable {d p n b r N M : ℕ} [Fact (Nat.Prime p)] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (s : Fin 3 → ℕ)


abbrev Cells (s : Fin 3 → ℕ) := Σ i, Fin (s i)
abbrev Rows (s : Fin 3 → ℕ) := Σ i, Fin (s i) → ℤ

def testRow (p : ℕ) [Fact (Nat.Prime p)] (u : Rows s) :
    (Cells s → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun y := ev (fun j => y ⟨u.1,j⟩) u.2
  map_add' x y := by simp [ev,smul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [ev,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..

lemma cells_bound (hs : ∀ i, s i ≤ r) :
    finrank (ZMod p) (Cells s → ZMod p) ≤ 3*r := by
  simp only [finrank_pi,Cells,Fintype.card_sigma,Fintype.card_fin]
  exact (sum_le_sum (s:=univ) (fun i _ => hs i)).trans (by simp)

def slot (g : Fin d → Cells s → ZMod p) (i : Fin 3) (k : Vec d →ₗ[ℝ] ℝ) :
    Fin (s i) → ZMod p := fun j => residueMap g k ⟨i,j⟩

def killed (g : Fin d → Cells s → ZMod p) (U : Set (Vec d →ₗ[ℝ] ℝ))
    (M : ℕ) (i : Fin 3) := weakSpace U (slot s g i) M

#print axioms cells_bound

end Cyclic.Orders.Joint.Reclose
end
