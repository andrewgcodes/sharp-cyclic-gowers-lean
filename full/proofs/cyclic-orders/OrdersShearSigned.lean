import OrdersShearSigns
import OrdersSeedFinite

/-! Unpack the actual signed witnesses produced by prime
transfer. A single affine chart suffices for the product
with the prescribed widths and a shared amplitude. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}
open NearFour.Exact (Stable)
open scoped ComplexConjugate
variable {w : ZMod N → ℂ} {m l : ℕ}


theorem factors_affine {f : ZMod N → ℂ} (h : Seed.Factors m l f) :
    AffineTest m l f := by
  obtain ⟨h₁,h₂,a,⟨_,r,hr,u,w,F,hf,he⟩,⟨_,s,hs,v,g,H,φ,hg,he'⟩,hx⟩ := h
  have hb : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  refine ⟨r,hr,s,hs,fun z => u (a+z),fun z => v (φ z),
    fun z => conj (w (a+z))*g (φ z),oppositeCubic F,H,affine_pair hb hf hg a φ,?_⟩
  intro x
  rw [hx,he,he',value_product]

theorem signed_affine {f : ZMod N → ℂ} (h : Seed.Signed m l f) :
    AffineTest m l f := by
  rcases h with h|h
  · exact factors_affine h
  simpa only [starRingEnd_self_apply] using (factors_affine h).conjugate

theorem pull_affine {C n P : ℕ} {f : ZMod N → ℂ} (h : Seed.Pulled C n P f) :
    ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ 8*N ≤ p ∧
      ∃ (t : ZMod N) (q : Fin (copies N p)) (g : ZMod p → ℂ),
        AffineTest (C*n^2) (C*n) g ∧ Bdd g ∧ f = pullTest t q.val g := by
  obtain ⟨p,hp,hP,h8,t,q,g,hg,hb,he⟩ := h
  exact ⟨p,hp,hP,h8,t,q,g,signed_affine hg,hb,he⟩

#print axioms factors_affine
#print axioms signed_affine
#print axioms pull_affine

end Cyclic.Orders.Joint.Shear
end
