import OrdersMenuTwo

/-! A line through the sampled point costs one ordinary vector of
integer coefficients. The other vector is fixed, with no bound
needed on the induced readout. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec)
variable {I H V : Type} [AddCommGroup V] {d n l : ℕ}

def rebase (M : Sheet I H V d) (L : Vec l →ₗ[ℝ] (I → ℝ)) :
    Sheet (Fin l) H V 0 where
  D := 0
  cols := Fin.elim0
  Q := M.Q.comp L.toAddMonoidHom
  read := M.read.comp (L.toAddMonoidHom.prodMap (AddMonoidHom.id _))

theorem line_mem (M : Sheet I H V d) (L : Vec l →ₗ[ℝ] (I → ℝ))
    {z : Vec l} {e : H → ℝ} (hz : Bounded n z) (hi : Integral z) (he : Bounded n e)
    (hq : Integral (e - M.Q (L z))) :
    (rebase M L).admissible n (M.read (L z,e)) := by
  let J := rebase M L
  have hc : ev J.cols 0 = 0 := by simp [ev]
  refine ⟨0,z,e,0,by simp,hz,he,fun i => by simp,?_,hq,?_,?_⟩
  · simpa [J,rebase] using hi
  · change Integral (0 - J.Q (ev J.cols 0))
    rw [hc,map_zero,sub_zero]
    exact Integral.zero
  change _ = M.read (L z,e) + (0:ℕ) • _
  rw [zero_smul,add_zero]

namespace Plane
variable {p r s k : ℕ} [Module ℝ V] {A : ZMod p × ZMod p → Prop}
  {q : ZMod p → ZMod p → V} (M : Plane p r s d n A q)

theorem line_box (L : Vec l →ₗ[ℝ] (Index r s → ℝ)) (B K : ℕ)
    (hK : 2 ≤ K) (hB : k+2*n ≤ B*K)
    (hr : (B+6)*(l+(d+d)) + 1 ≤ (2^K)^3) :
    ∃ m ≤ (B+6)*(l+(d+d)), ∃ U : Fin m → V,
    ∀ {J : Type} [Fintype J] (f : J → ZMod p × ZMod p) (w : J → ℤ),
      cost w ≤ 2^k → (∀ i, w i ≠ 0 → A (f i)) →
      ∀ z : Vec l, Bounded (k+2*n) z → Integral z → eval (M.T ∘ f) w = L z →
      IBox (8*K) U (eval (Function.uncurry q ∘ f) w) := by
  let A₀ := M.model 0 (Fin.elim0 : Fin 0 → Index r s → ℝ)
  have hs : Sheet.size (Fin l) (Fin d) 0 = l+(d+d) := by simp [Sheet.size]
  obtain ⟨m,hm,U,hU⟩ := (rebase A₀ L).private_box B hK (by rwa [hs])
  refine ⟨m,by rwa [hs] at hm,U,?_⟩
  intro J _ f w hw hf z hz hi he
  obtain ⟨e,_,hb,hq',hv⟩ := M.measure 0 (Fin.elim0 : Fin 0 → Index r s → ℝ) f w hw hf
  rw [he] at hq' hv
  rw [hv]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hB
  exact hU _ (line_mem A₀ L (fun i => (hz i).trans h) hi (fun i => (hb i).trans h) hq')

#print axioms line_box
end Plane
end Cyclic.Orders.Joint.Menu
end
