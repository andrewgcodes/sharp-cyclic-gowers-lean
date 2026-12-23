import OrdersPrivateShift

/-! Each sampled plane chooses its response list using only its
own chart and the public seed. The choice covers all translations
and all later nominations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
namespace Plane
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n m h b k t o K l : ℕ}
  [Fact (Nat.Prime p)] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

def Serves (M : Plane p r s d n A q) (b k t : ℕ) (σ : Seed p m h)
    (U : Fin l → V) (L : ℕ) :=
  ∀ {J : Type} [Fintype J] {S : J → ZMod p → Prop} {w : J → ℤ}
    {a a₀ : ZMod p} {T : ZMod p → Prop}
    (C : Correction S w a a₀ k T (mult σ.1))
    (c : Dilation.Strings (2^t) h) (j₀ : J) (x : J → ZMod p) (u v : ZMod p),
    cost w ≤ 2^b → (∑ j, w j = 0) → eval x w = 0 →
    (∀ j, w j ≠ 0 → S j a ∧ S j a₀) →
    (∀ j z, S j z → A (z+u,x j+v)) →
    C.l-C.m = Dilation.code σ.2 c →
    (∀ i j, T i → T j → Aligned C.u (shifted M.Z u) j₀ i j) →
    IBox L U (C.result (fun j z => q (z+u) (x j+v)))

def width (B r s d h : ℕ) := (B+6)*((r+1+h)*(s+1)+((r+1)*(s+1)+(d+d)))

set_option maxHeartbeats 600000 in
theorem serve (M : Plane p r s d n A q) (σ : Seed p m h) (B K : ℕ)
    (hK : 2 ≤ K) (hB : b+k+o+t+3+2*n ≤ B*K) (hh : h ≤ 2^o)
    (hr : width B r s d h + 1 ≤ (2^K)^3) :
    ∃ l ≤ width B r s d h, ∃ U : Fin l → V, M.Serves b k t σ U (8*K) := by
  obtain ⟨α,hα⟩ := shifted_lift M.hz
  have hprice : (B+6)*(price (Option (Fin r)) (Option (Fin s)) h+
      ((r+1)*(s+1)+(d+d))) = width B r s d h := by simp [price,width]
  obtain ⟨l,hl,U,H⟩ := M.outputs (H:=Option (Fin s)) id α σ B K hK hB hh
    (by rwa [hprice])
  refine ⟨l,hl.trans_eq hprice,U,?_⟩
  intro J _ S w a a₀ T C c j₀ x u v hw hw' hx hs ha he h
  let z := fun y : J × ZMod p => (y.2+u,x y.1+v)
  exact H C c j₀ z (shifted M.Z u) (shifted M.Y v ∘ x) hw hs
    (fun y => ha y.1 y.2) (fun _ => rfl) he (hα u) (shifted_bound M.hz u)
    h (shifted_digits M.hy v x w hw' hx) (fun j => shifted_bound M.hy v _)

#print axioms serve
end Plane
end Cyclic.Orders.Joint.Menu
end
