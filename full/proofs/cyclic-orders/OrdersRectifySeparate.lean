import OrdersRectifyBox

/-! A short real error plus torsion of bounded order. A product
of four admissible orders suffices to split the cocycle identity
itself, before working on any primary components. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

def Admissible (π : E →+ G) (M : ℕ) (R : ℝ) (x : G) :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ Close π R (m • x)

def TorsionAt (M : ℕ) (x : G) := ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ m • x = 0

lemma split {x : G} (hx : Admissible π M R x) :
    ∃ z, ‖z‖ ≤ R ∧ TorsionAt M (x-π z) := by
  obtain ⟨m,hm,hM,z,hz,he⟩ := hx
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨(m:ℝ)⁻¹ • z,?_,m,hm,hM,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast hm))).trans hz
  rw [smul_sub,← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ m ((m:ℝ)⁻¹ • z),
    smul_inv_smul₀ hp.ne',he,sub_self]

lemma TorsionAt.sub {x y : G} {N : ℕ} (hx : TorsionAt M x) (hy : TorsionAt N y) :
    TorsionAt (M*N) (x-y) := by
  obtain ⟨m,hm,hM,h⟩ := hx
  obtain ⟨n,hn,hN,h'⟩ := hy
  exact ⟨m*n,Nat.mul_pos hm hn,Nat.mul_le_mul hM hN,by
    rw [smul_sub,mul_smul,mul_smul,h',smul_zero,smul_comm,h,smul_zero,sub_zero]⟩

theorem long_kills (h : Long π L) {z : E}
    (hz : ‖z‖ ≤ R) (hL : M*R ≤ L) (ht : TorsionAt M (π z)) :
    π z = 0 := by
  obtain ⟨m,hm,hM,he⟩ := ht
  have h₁ : ‖m • z‖ ≤ L := (norm_nsmul_le).trans
    ((mul_le_mul (Nat.cast_le.mpr hM) hz (norm_nonneg _) (Nat.cast_nonneg _)).trans hL)
  have h₂ := h.short (m • z) h₁ ((map_nsmul π m z).trans he)
  have h₃ := h.W.smul_mem (m:ℝ)⁻¹ h₂
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))] at h₃
  exact h.kill z h₃

theorem separate (h : Long π L) (hL : (M:ℝ)^4*(4*R) ≤ L)
    {x y z w : G} {a b c d : E}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) (hd : ‖d‖ ≤ R)
    (hx : TorsionAt M (x-π a)) (hy : TorsionAt M (y-π b))
    (hz : TorsionAt M (z-π c)) (hw : TorsionAt M (w-π d))
    (he : x+y=z+w) :
    (x-π a)+(y-π b)=(z-π c)+(w-π d) := by
  let v := (c-a)-(b-d)
  have hh : (x-π a)+(y-π b)-((z-π c)+(w-π d)) = π v := by
    unfold v
    rw [sub_add_sub_comm,sub_add_sub_comm z,he,map_sub,map_sub,map_sub]
    abel
  rw [← sub_eq_zero,hh]
  apply long_kills h (M:=(M*M)*(M*M)) (R:=4*R)
  · unfold v
    apply (norm_sub_le _ _).trans
    linarith [norm_sub_le c a,norm_sub_le b d]
  · simpa only [Nat.cast_mul,show (M:ℝ)^4 = ((M:ℝ)*M)*(M*M) by ring] using hL
  rw [← hh,show (x-π a)+(y-π b)-((z-π c)+(w-π d)) =
    ((x-π a)-(z-π c))-((w-π d)-(y-π b)) by abel]
  exact (hx.sub hz).sub (hw.sub hy)

#print axioms separate
end Cyclic.Orders.Joint.Rectify
end
