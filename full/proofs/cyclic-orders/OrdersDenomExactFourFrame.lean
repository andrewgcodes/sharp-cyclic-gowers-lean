import OrdersDenomExactFourPacking

/-! Normalize all periods in one step. Widths are charged through
packing in the quotient lattice instead of a determinant estimate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Periods
open Finset Module Anchor
open scoped Classical
set_option autoImplicit false
variable {d m n b g r D : ℕ}

lemma build {U : Vec d} {u : Fin d → Z m}
    (hu : ∀ z, read u z = 0 ↔ dot U (realZ z) = 0)
    (hd : d ≤ 2^g) (hr : r ≤ d) (hD : (g+b+n+7)*d ≤ D)
    {β : Fin r → E u (2^(n+2))} {dual : E u (2^(n+2)) →ₗ[ℝ] Vec r}
    (hβ : ∀ i, β i ∈ lattice u (2^(n+2)))
    (hint : ∀ x ∈ lattice u (2^(n+2)), ∀ i, ∃ a : ℤ, dual x i = (a:ℝ))
    (hrec : ∀ x ∈ Submodule.span ℝ (lattice u (2^(n+2)) : Set (E u (2^(n+2)))),
      x = ∑ i, dual x i • β i)
    (hp : ∀ i, 0 < ‖β i‖)
    (hb : ∀ i x, |dual x i| * ‖β i‖ ≤ (2:ℝ)^b * ‖x‖)
    (he : ∀ i j, dual (β j) i = if i = j then 1 else 0) :
    Nonempty (Frame n D U r) := by
  let P := (space u (2^(n+2))).mkQ
  let W (i : Fin r) := ⌊(2:ℝ)^(b+n) / ‖β i‖⌋₊
  have hw (i) : (W i:ℝ) * ‖β i‖ ≤ (2:ℝ)^(b+n) := by
    apply (le_div_iff₀ (hp i)).mp
    exact Nat.floor_le (by positivity)
  obtain ⟨L,hL⟩ := linear_readout hu (2^(n+2))
  refine ⟨⟨hr,dual.comp P,fun i => L (β i),fun i => W i+1,?_,?_,?_,?_,?_⟩⟩
  · intro z
    exact hint _ (project_mem u _ z)
  · intro z hz h0
    have hh : P (realZ z) = 0 := kill ((hu _).mpr h0) hz
    rw [LinearMap.comp_apply,hh,map_zero]
  · intro x
    have hx : P x = ∑ i, dual (P x) i • β i := hrec _ (full _ _ _)
    rw [← hL x,show (space u (2^(n+2))).mkQ x = P x by rfl]
    refine (congrArg L hx).trans ?_
    rw [map_sum,dot_apply]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  · intro x hx i
    have hs : ‖P x‖ ≤ (2:ℝ)^n := (Submodule.Quotient.norm_mk_le _ _).trans hx
    have ha : |dual (P x) i| ≤ (2:ℝ)^(b+n)/‖β i‖ := by
      rw [le_div_iff₀ (hp i),pow_add (2:ℝ) b n]
      exact (hb i _).trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [Nat.cast_add,Nat.cast_one]
    exact ha.trans (Nat.lt_floor_add_one _).le
  · exact (count_widths hd hr hβ he hw).trans (Nat.pow_le_pow_right (by decide) hD)

lemma dim_le {t A : ℕ} (ht : 2 ≤ t) (hd : d ≤ A*t^9) :
    d ≤ 2^((A+9)*t^8) := by
  calc
    d ≤ 2^A * (2^t)^9 :=
      hd.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul]
      have ht' : t ≤ t^8 := le_self_pow₀ (by omega) (by decide)
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        ((Nat.mul_le_mul_right 9 ht').trans_eq (Nat.mul_comm _ _))

theorem frames (hsey : Seysen) (A : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ t : ℕ, 2 ≤ t → ∀ {d : ℕ}, d ≤ A*t^9 →
      ∀ U : Vec d, ∃ r : ℕ, Nonempty (Frame (A*t^8) (B*t^17) U r) := by
  obtain ⟨C,hC,h⟩ := hsey A hA
  refine ⟨(A+9+C+A+7)*A,Nat.mul_pos (by omega) hA,?_⟩
  intro t ht d hd U
  obtain ⟨m,u,hu⟩ := encode U
  let p := 2^(A*t^8+2)
  let r := finrank ℝ (Submodule.span ℝ (lattice u p : Set (E u p)))
  have hr : r ≤ d := dimension _ _
  have hr' : r ≤ A*t^16 :=
    hr.trans (hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))))
  obtain ⟨β,dual,hβ,hint,hrec,hpos,hb,he⟩ := h t ht hr' _ (discrete u p) rfl
  refine ⟨r,build hu (dim_le ht hd) hr ?_ hβ hint hrec hpos hb he⟩
  have h₁ : (A+9)*t^8+C*t^8+A*t^8+7 ≤ (A+9+C+A+7)*t^8 := by
    have : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.add_mul]
    omega
  exact (Nat.mul_le_mul h₁ hd).trans_eq (by ring)

#print axioms frames
end Cyclic.Orders.NearFour.Exact.Periods
end
