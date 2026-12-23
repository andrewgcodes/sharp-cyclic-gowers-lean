import OrdersPrivateGain

/-! Choose the private family before seeing any shifts. The
capacity input uses its actual rank at the three planes through
the sampled point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu.Plane (width factor)
open Cyclic.Orders.Joint.Dilation (Seed)

namespace Private
variable {p A B J b t k i l o K : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V]
  [Module ℝ V] {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}

theorem lists (P : Private (A*t^b) (A*t^(b+1)) D F) (m : ℕ)
    (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hB : k+i+l+o+t^b+3+2*(A*t^b) ≤ B*t^b) (hh : J*t^(b+1) ≤ 2^o)
    (hr : width B (A*t^b) (A*t^b) (A*t^(b+1)) (J*t^(b+1)) + 1 ≤ (2^(t^b))^3) :
    ∃ d ≤ 18*factor A B J*(t^b)^3,
      ∃ U : Seed p m (J*t^(b+1)) → Point (ZMod p) → Fin d → V,
        (∀ σ z, P.Valid z k i l (t^b) σ (U σ z) (8*t^b)) ∧
        ∀ K : ℕ, K*(1+d*t) ≤ K*(1+18*factor A B J)*t^(2*b+2) := by
  have hsize : 2 ≤ t^b := ht.trans (by simpa using Nat.pow_le_pow_right (show 0 < t by omega) hb)
  obtain ⟨U,hU⟩ := P.menus (b:=k) (k:=i) (l:=l) (t:=t^b) B (t^b) m _ hsize hB hh hr
  exact ⟨_,Menu.Plane.private_rate A B J t b ht hb,U,hU,fun K =>
    Menu.Plane.capacity_rank A B J K t b _ ht le_rfl⟩

#print axioms lists
end Private
end Cyclic.Orders.Joint.Response
end
