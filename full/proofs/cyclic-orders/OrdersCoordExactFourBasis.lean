import OrdersCoordExactFourReduce
import OrdersCoordExactFourQuot

/-! Coordinates in the projected lattice. Rescale each basis vector
to unit length and rescale its dual reciprocally. The bounds then
depend on the reduction constant and rank only. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Finset Module
open scoped Classical
set_option autoImplicit false
variable {q h p m r u : ℕ} {D Z T W : ℝ}

namespace System
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
  (G : System Λ q D)

def pack : E →ₗ[ℝ] Vec q :=
  LinearMap.pi fun i => ‖G.b i‖ • ((LinearMap.proj i).comp G.dual)

def coeff : Vec q →ₗ[ℝ] Vec q :=
  LinearMap.pi fun i => ‖G.b i‖⁻¹ • (LinearMap.proj i)

def basis (i : Fin q) : Vec q := Pi.single i ‖G.b i‖

def unpack : Vec q →ₗ[ℝ] E := (Fintype.linearCombination ℝ G.b).comp G.coeff

lemma coeff_apply (x : Vec q) (i : Fin q) : G.coeff x i = ‖G.b i‖⁻¹ * x i := rfl

lemma coeff_pack (x : E) : G.coeff (G.pack x) = G.dual x := by
  ext i
  exact inv_mul_cancel_left₀ (G.pos i).ne' (G.dual x i)

lemma coeff_basis (i j : Fin q) : G.coeff (G.basis j) i = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst i
    simp [basis,coeff_apply,(G.pos j).ne']
  simp [basis,coeff_apply,he]

lemma expand_basis (z : Vec q) (i : Fin q) :
    (∑ j, z j • G.basis j) i = z i * ‖G.b i‖ := by
  simp [Finset.sum_apply,basis,Pi.single_apply,mul_ite]

lemma reconstruct (x : Vec q) : ∑ i, G.coeff x i • G.basis i = x := by
  ext i
  rw [expand_basis,coeff_apply,mul_comm ‖G.b i‖⁻¹,mul_assoc,inv_mul_cancel₀ (G.pos i).ne',mul_one]

lemma unpack_apply (x : Vec q) : G.unpack x = ∑ i, G.coeff x i • G.b i :=
  Fintype.linearCombination_apply ℝ G.b (G.coeff x)

lemma unpack_pack {x : E} (hx : x ∈ Λ) : G.unpack (G.pack x) = x := by
  rw [unpack_apply,coeff_pack]
  exact (G.expand x hx).symm

lemma pack_le (hD : 0 ≤ D) (x : E) : ‖G.pack x‖ ≤ D*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖‖G.b i‖ * G.dual x i‖ ≤ _
  rw [mul_comm,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  exact G.bound i x

lemma unpack_le (x : Vec q) : ‖G.unpack x‖ ≤ (q:ℝ)*‖x‖ := by
  rw [unpack_apply]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _i : Fin q, ‖x‖)
  · refine sum_le_sum fun i _ => ?_
    rw [norm_smul,coeff_apply,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      mul_comm ‖G.b i‖⁻¹,mul_assoc,inv_mul_cancel₀ (G.pos i).ne',mul_one]
    exact norm_le_pi_norm x i
  simp

lemma basis_norm (i : Fin q) : ‖G.basis i‖ = ‖G.b i‖ := by simp [basis,Pi.norm_single]

lemma correction_mem (ω d : Vec q) (hi : Coord.integral (G.coeff ω - d)) :
    G.unpack (ω - ∑ i, d i • G.basis i) ∈ Λ := by
  rw [unpack_apply]
  apply Λ.sum_mem
  intro i _
  have hc : G.coeff (ω - ∑ i, d i • G.basis i) i = (G.coeff ω - d) i := by
    simp only [map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
      coeff_basis,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  obtain ⟨n,hn⟩ := hi i
  rw [hc,hn,Int.cast_smul_eq_zsmul]
  exact Λ.smul_mem _ (G.mem i)

lemma correction_norm (hb : ∀ i, ‖G.b i‖ ≤ D) (ω d : Vec q)
    (hω : ‖ω‖ ≤ 4) (hd : ‖d‖ ≤ 4) :
    ‖G.unpack (ω - ∑ i, d i • G.basis i)‖ ≤ (q:ℝ)*(4+(q:ℝ)*(4*D)) := by
  apply (G.unpack_le _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (norm_sub_le _ _).trans
  apply add_le_add hω
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i : Fin q, (4:ℝ)*D)
  · apply sum_le_sum
    intro i _
    rw [norm_smul,G.basis_norm]
    exact mul_le_mul ((norm_le_pi_norm d i).trans hd) (hb i) (norm_nonneg _) (by norm_num)
  simp

end System

namespace Cut
variable {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {C : Cut m r h u T} (F : System (lattice γ χ) h Z)
  (G : System (C.projected γ χ) q D)

theorem basis_bound (hD : 0 ≤ D) (hW : W ≤ 1) (he : C.Y = F.omitLong W)
    (i : Fin q) : ‖G.b i‖ ≤ D := by
  obtain ⟨x,hx,hy,hz⟩ := (C.mem_projected γ χ).mp (G.mem i)
  rw [he] at hy
  obtain ⟨j,hj,hne⟩ : ∃ j, 2*‖F.b j‖ ≤ W ∧ G.dual (C.K.mkQ (F.b j)) i ≠ 0 := by
    by_contra! h
    have hh : G.dual (C.K.mkQ x) i = 0 := by
      rw [F.expand x hx,map_sum,map_sum,Finset.sum_apply]
      apply sum_eq_zero
      intro j _
      by_cases hj : 2*‖F.b j‖ ≤ W
      · rw [map_smul,map_smul,Pi.smul_apply,h j hj,smul_zero]
      rw [F.vanished hy j hj,zero_smul,map_zero,map_zero,Pi.zero_apply]
    rw [hz,G.unit,if_pos rfl] at hh
    exact one_ne_zero hh
  have hm : C.K.mkQ (F.b j) ∈ C.projected γ χ :=
    (C.mem_projected γ χ).mpr ⟨_,F.mem j,by rw [he]; exact F.short_mem hj,rfl⟩
  obtain ⟨n,hn⟩ := G.integer _ hm i
  have ha : 1 ≤ |G.dual (C.K.mkQ (F.b j)) i| := by
    rw [hn] at hne ⊢
    have h0 : n ≠ 0 := by exact_mod_cast hne
    exact_mod_cast (show 1 ≤ |n| by rw [le_abs]; omega)
  refine (le_mul_of_one_le_left (norm_nonneg _) ha).trans ((G.bound i _).trans ?_)
  apply mul_le_of_le_one_right hD
  exact (Submodule.Quotient.norm_mk_le _ _).trans (by linarith)

end Cut
#print axioms System.correction_mem
#print axioms Cut.basis_bound
end Cyclic.Orders.NearFour.Exact.Grid
