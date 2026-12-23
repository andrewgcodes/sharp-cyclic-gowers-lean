import OrdersRecloseTests

/-! Integer square identities on the four
actual inputs. Nothing is assumed about the lift or the
dictionary away from the selected support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
variable {d q m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Vec m →ₗ[ℝ] Vec q) (A : Vec m →ₗ[ℝ] V) (χ : Vec q →ₗ[ℝ] V)
open NearFour.Slope (alt4 Quad)
open Response (Point)
variable {p : ℕ} {T : ZMod p → Prop} {u : Point (ZMod p)}
    {R ρ : ℝ} {F : ZMod p → Vec d} {k : Vec d →ₗ[ℝ] ℝ}


lemma alt_integral (hu : Quad T u) (h : ∀ x, T x → integral (F x)) :
    integral (alt4 F u) := by
  convert ((h _ hu.1).sub (h _ hu.2.2.1)).sub
    ((h _ hu.2.2.2).sub (h _ hu.2.1)) using 1
  unfold alt4
  abel

lemma alt_bound (hu : Quad T u) (h : ∀ x, T x → ‖F x‖ ≤ R) :
    ‖alt4 F u‖ ≤ 4*R := by
  have h₁ := (norm_add_le _ _).trans (add_le_add (h _ hu.1) (h _ hu.2.1))
  have h₂ := (norm_sub_le _ _).trans (add_le_add h₁ (h _ hu.2.2.1))
  exact ((norm_sub_le _ _).trans (add_le_add h₂ (h _ hu.2.2.2))).trans (by linarith)

lemma alt_shear {G : ZMod p → Vec (q+m)} {Q : ZMod p → Vec q}
    {w : ZMod p → Vec m} (hu : Quad T u) (hQ : alt4 Q u = 0)
    (h : ∀ x, T x → integral (G x - model B (Q x) (w x))) :
    integral (alt4 G u - shear B (alt4 w u)) := by
  have hi := alt_integral (F:=fun x => G x - model B (Q x) (w x)) hu h
  have he : alt4 (fun x => G x - model B (Q x) (w x)) u =
      alt4 G u - (insertTop m (alt4 Q u) + shear B (alt4 w u)) := by
    simp only [alt4,model,map_add,map_sub]
    abel
  rwa [he,hQ,map_zero,zero_add] at hi

lemma alt_read {G : ZMod p → Vec q} {C Y : ZMod p → V}
    (hu : Quad T u) (hY : alt4 Y u = 0)
    (h : ∀ x, T x → χ (G x) + C x = Y x) :
    χ (alt4 G u) = -alt4 C u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hY]
  unfold alt4
  rw [← h _ hu.1,← h _ hu.2.1,← h _ hu.2.2.1,← h _ hu.2.2.2,map_sub,map_sub,map_add]
  abel

#print axioms alt_integral
#print axioms alt_bound
#print axioms alt_shear
#print axioms alt_read

end Cyclic.Orders.Joint.Reclose
end
