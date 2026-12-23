import OrdersCoordExactFourReduce

/-! Split large integer coefficients without charging their absolute
size. Consecutive integer parts of equally spaced multiples give a
prescribed number of blocks, each within one of the average. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Finset
open scoped Classical
set_option autoImplicit false

lemma distribute (B : ℕ) (hB : 0 < B) (z : ℤ) :
    ∃ c : Fin B → ℤ, (∑ i, c i) = z ∧ ∀ i, |(c i : ℝ)| ≤ |(z:ℝ)|/B + 1 := by
  let f (i : ℕ) : ℤ := ⌊(i:ℝ) * (z:ℝ) / B⌋
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨fun i => f (i.val+1)-f i.val,?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i) B,sum_range_sub]
    simp [f,mul_div_cancel_left₀ _ hb.ne']
  intro i
  have h (j : ℕ) : (f j:ℝ) ≤ (j:ℝ)*z/B ∧ (j:ℝ)*z/B < (f j:ℝ) + 1 :=
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hl := h i.val
  have hu := h (i.val+1)
  have he : |(z:ℝ)/B| = |(z:ℝ)|/B := by rw [abs_div,abs_of_nonneg hb.le]
  rw [Nat.cast_succ,add_mul,one_mul,add_div] at hu
  rw [Int.cast_sub,← he,abs_le]
  constructor <;> linarith [neg_abs_le ((z:ℝ)/B),le_abs_self ((z:ℝ)/B)]

variable {p m r h M B : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {D W : ℝ}
local notation "Λ" => lattice γ χ

lemma System.split (F : System Λ h D) (hW : 0 ≤ W)
    (hB : 0 < B) {x : Space m r} (hx : x ∈ Λ) (hl : F.omitLong W x = 0)
    (hbudget : 2*D*‖x‖ ≤ B*W) (i : Fin h) :
    ∃ v : Fin B → Space m r, (∀ j, v j ∈ Λ ∧ ‖v j‖ ≤ W) ∧
      ∑ j, v j = F.dual x i • F.b i := by
  by_cases hi : 2*‖F.b i‖ ≤ W
  · obtain ⟨z,hz⟩ := F.integer x hx i
    obtain ⟨c,hc,hb⟩ := distribute B hB z
    refine ⟨fun j => c j • F.b i,fun j => ⟨(Λ).smul_mem _ (F.mem i),?_⟩,?_⟩
    · change ‖c j • F.b i‖ ≤ W
      rw [← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)).trans ?_
      have h := F.bound i x
      rw [hz] at h
      have hp : (0:ℝ) < B := by exact_mod_cast hB
      rw [add_mul,one_mul,div_mul_eq_mul_div]
      have hd : |(z:ℝ)| * ‖F.b i‖ / B ≤ W/2 := by
        rw [div_le_iff₀ hp]; nlinarith
      linarith
    rw [← Finset.sum_smul,hc,hz,Int.cast_smul_eq_zsmul]
  refine ⟨fun _ => 0,fun _ => ⟨(Λ).zero_mem,by simpa using hW⟩,?_⟩
  simp [F.vanished hl i hi]

theorem System.blocks [NeZero p] (F : System Λ h D) (hw : 0 ≤ W) (hw' : W < 1/2)
    (hB : 0 < B) (hm : h*B ≤ M) {x : Space m r} (hx : x ∈ Λ)
    (hl : F.omitLong W x = 0) (hbudget : 2*D*‖x‖ ≤ B*W) :
    Cubic.Blocks (smallActive γ χ W) M x.1 := by
  choose v hv he using F.split hw hB hx hl hbudget
  let e := (Fintype.equivFin (Fin h × Fin B)).symm
  refine ⟨_,by simpa only [Fintype.card_prod,Fintype.card_fin] using hm,
    fun i => (v (e i).1 (e i).2).1,fun i => small hw' (hv _ _).1 (hv _ _).2,?_⟩
  rw [e.sum_comp (fun i : Fin h × Fin B => (v i.1 i.2).1)]
  have heq : ∑ i : Fin h × Fin B, v i.1 i.2 = x := by
    rw [Fintype.sum_prod_type]
    simp only [he]
    exact (F.expand x hx).symm
  simpa only [Prod.fst_sum] using congrArg Prod.fst heq

#print axioms distribute
#print axioms System.blocks
end Cyclic.Orders.NearFour.Exact.Grid
