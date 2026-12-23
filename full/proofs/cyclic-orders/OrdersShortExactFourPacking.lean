import OrdersShortExactFourDivide

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

/-- Saturate a large ball in the kernel of a chain by taking at least
R/(2 λ) centred lifts at each stage, with radius cost at most R. -/
lemma Flag.pack (h : Flag Λ P s) (hr : 0 < R) (hu : ∀ y ∈ s, y ≤ R) :
    ∃ (α : Type) (_ : Fintype α) (f : α → E), Function.Injective f ∧
      (∀ i, f i ∈ Λ ∧ P (f i) = 0 ∧ ‖f i‖ ≤ (s.length:ℝ)*R) ∧
      R^s.length ≤ (Fintype.card α:ℝ) * 2^s.length * s.prod := by
  induction h with
  | nil =>
    exact ⟨Unit,inferInstance,fun _ => 0,Function.injective_of_subsingleton _,by simp,by simp⟩
  | @step L Q t p h ht ih =>
    rw [List.forall_mem_cons] at hu
    obtain ⟨α,inst,f,hf,he,hc⟩ := ih hu.2
    have hp := p.pos
    let N := ⌊R/(2*‖p.v‖)⌋₊ + 1
    have hn : R ≤ (N:ℝ)*2*‖p.v‖ := by
      rw [mul_assoc,← div_le_iff₀ (by positivity)]
      simp only [N,Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    have hsize (j : Fin N) : (j.val:ℝ) * ‖p.v‖ ≤ R/2 := by
      have h : (j.val:ℝ) ≤ R/(2*‖p.v‖) :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans (Nat.floor_le (by positivity))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have hl (i : α) : ∃ x ∈ L, p.proj x = f i ∧ ‖x‖ ≤ ‖f i‖ + ‖p.v‖/2 := by
      obtain ⟨x,hx,he⟩ := (p.mem_image _).mp (he i).1
      obtain ⟨y,hy,hy',hb,_⟩ := p.centered hx
      exact ⟨y,hy,hy'.trans he,by rwa [he] at hb⟩
    choose w hw hw' hb using hl
    let g := fun z : α × Fin N => w z.1 + (z.2.val:ℝ) • p.v
    have hg (z : α × Fin N) : p.proj (g z) = f z.1 := by simp [g,hw']
    refine ⟨α × Fin N,inferInstance,g,?_,?_,?_⟩
    · rintro ⟨i,j⟩ ⟨i',j'⟩ h
      have hidx : i = i' := hf (by rw [← hg (i,j),h,hg])
      subst i'
      have hx := congrArg p.φ h
      simp only [g,map_add,map_smul,p.unit,smul_eq_mul,mul_one,add_right_inj,Nat.cast_inj] at hx
      exact Prod.ext rfl (Fin.ext hx)
    · rintro ⟨i,j⟩
      refine ⟨L.add_mem (hw i) ?_,?_,?_⟩
      · rw [Nat.cast_smul_eq_nsmul]
        exact L.toAddSubgroup.nsmul_mem p.mem _
      · rw [LinearMap.comp_apply,hg]; exact (he i).2.1
      · apply (norm_add_le _ _).trans
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),List.length_cons,
          Nat.cast_succ]
        dsimp only
        linarith only [hb i,hsize j,(he i).2.2,hu.1]
    · rw [List.length_cons,pow_succ,List.prod_cons,Fintype.card_prod,Fintype.card_fin,
        Nat.cast_mul]
      have hp' : 0 ≤ t.prod := List.prod_nonneg (fun y hy => (ht.positive _ hy).le)
      exact (mul_le_mul hc hn hr.le (by positivity)).trans_eq (by rw [pow_succ];ring)

namespace Block
variable (a : Block Λ P ι)

include a in
lemma pack_upper {α : Type} [Fintype α] {f : α → E}
    (hf : Function.Injective f) (he : ∀ i, f i ∈ Λ ∧ P (f i) = 0 ∧ ‖f i‖ ≤ R)
    {d : ℝ} (hl : ∀ x ∈ Λ, x ≠ 0 → d ≤ ‖x‖)
    {m : ℕ} (hm : 0 < m) (hm' : 2*R < (m:ℝ)*d) :
    Fintype.card α ≤ m^(Fintype.card ι) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  choose z hz using fun (x : α) (i : ι) => a.integer i _ (he x).1 (he x).2.1
  let c : α → ι → ZMod m := fun x i => (z x i : ZMod m)
  have hinj : Function.Injective c := by
    intro x y h
    have hd (i) : (m:ℤ) ∣ z x i - z y i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
      exact sub_eq_zero.mpr (congrFun h i)
    choose l hl' using hd
    let v := ∑ i, l i • a.b i
    have hv : v ∈ Λ := Λ.sum_mem fun i _ => Λ.smul_mem _ (a.mem i)
    have hv' : f x - f y = (m:ℝ) • v := by
      have hxx (u : α) : f u = ∑ i, (z u i:ℝ) • a.b i := by
        simpa only [(he u).2.1,sub_zero,hz] using a.recov _ (he u).1
      rw [hxx x,hxx y,← sum_sub_distrib]
      unfold v
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sub_smul,← Int.cast_sub,hl',Int.cast_mul,Int.cast_natCast,mul_smul,
        Int.cast_smul_eq_zsmul]
    by_contra hne
    have hv₀ : v ≠ 0 := fun h => hne <| hf <| sub_eq_zero.mp (by rw [hv',h,smul_zero])
    have hn := norm_sub_le (f x) (f y)
    rw [hv',norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hn
    linarith only [(he x).2.2,(he y).2.2,hn,hm',
      mul_le_mul_of_nonneg_left (hl v hv hv₀) (Nat.cast_nonneg (α := ℝ) m)]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective c hinj

end Block
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
