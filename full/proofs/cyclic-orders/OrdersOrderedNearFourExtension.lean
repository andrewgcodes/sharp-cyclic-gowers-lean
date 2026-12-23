import OrdersOrderedNearFourBasic
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open U3.Predict
open scoped Pointwise
theorem changeDec {H V : Type} [AddCommGroup V] (D : Finset H) (f : H → V) (M : ℝ)
    (e e' : DecidableEq V) :
    (let _ := e; let G := D.image f; len (G+G) ≤ M) →
    (let _ := e'; let G := D.image f; len (G+G) ≤ M) := by
  rw [Subsingleton.elim e e']
  exact id

variable [NeZero p]

theorem tag_extension {D : Finset (ZMod p)} (hn : 2 ≤ n)
    (v : ZMod p → Fin d → ℤ) (ha : (p:ℝ)/2^n ≤ len D)
    (hd : len (graph D v + graph D v) ≤ 2^n * len D)
    (hv : ∀ x ∈ D, ∀ i, (v x i).natAbs ≤ 2^n) :
    ∃ (U : ZMod p → Fin d → ℤ) (c : Fin d → ℤ), Regular (20*n) U ∧
      (∀ x i, |(U x i : ℝ)| ≤ (2:ℝ)^n+(2:ℝ)^n) ∧ ∀ x ∈ D, v x = U x + c := by
  let : DecidableEq (ZMod p) := fun x y => Classical.propDecidable (x=y)
  let : DecidableEq (Fin d → ℤ) := fun x y => Classical.propDecidable (x=y)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hD : D.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos hp (by positivity : 0 < (2:ℝ)^n)).trans_le ha))
  have hD' := Cube.len_pos hD
  obtain ⟨U,c,T,_,_,he,hT,ht⟩ := Cube.representatives v D hD (2^n) (by
    rw [Counting.size,ZMod.card]
    exact (div_le_iff₀' (by positivity)).mp ha)
  refine ⟨U,c,?_,?_,he⟩
  · let G := Cube.points v D
    have hh0 : len (G+G) ≤ 2^n * len D := by
      exact changeDec D (fun x => (x,v x)) _ _ _ hd
    have hsmall : len (G-G) / len D ≤ (2:ℝ)^(n*2) := by
      have hh : len (G-G)*len G ≤ len (G+G)*len (G+G) := by
        unfold len
        exact_mod_cast ruzsa_triangle_inequality_sub_add_add G G G
      rw [show len G = len D from Cube.len_points v D] at hh
      have h₀ := hh0
      rw [div_le_iff₀ hD']
      apply le_of_mul_le_mul_right _ hD'
      exact (hh.trans (mul_self_le_mul_self (Cube.len_nonneg _) h₀)).trans_eq (by ring)
    have hT' : len T ≤ (2:ℝ)^(n*2) := by
      have h2 : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
      rw [pow_mul]
      nlinarith
    apply (len_card_iff (Cube.defects U)).mp
    apply (Cube.extension_bound v D U T ht hD).trans
    apply (mul_le_mul (pow_le_pow_left₀ (Cube.len_nonneg _) hT' 3)
      (pow_le_pow_left₀ (div_nonneg (Cube.len_nonneg _) hD'.le) hsmall 7)
      (pow_nonneg (div_nonneg (Cube.len_nonneg _) hD'.le) 7) (by positivity)).trans
    rw [← pow_mul,← pow_mul,← pow_add,show n*2*3+n*2*7 = 20*n by omega]
  · intro x i
    obtain ⟨_,_,hu⟩ := ht x
    obtain ⟨u,h₁,w,h₂,h₃⟩ := mem_sub.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h₂
    have hh : v a i - v b i = U x i := congrFun (congrArg Prod.snd h₃) i
    rw [← hh,Int.cast_sub]
    apply (abs_sub _ _).trans
    have hw (y) (hy : y ∈ D) : |(v y i:ℝ)| ≤ 2^n := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast hv y hy i
    exact add_le_add (hw a ha) (hw b hb)

end GraphLift
end Cyclic.Orders.NearFour
end
