import OrdersPaper
import OrdersMalcevTraditional

/-!
# The cyclic dimension theorem in terms of a cube average

This file is a second entry point for the dimension theorem. It spells out
the norm hypothesis, compactness on every layer and injectivity of the
orbit on a full period. The raw moment and the exponent comparison use
the same test of largeness. No assertion here identifies the particular
lower-bound examples in the written and formal proofs.
-/

noncomputable section
open scoped NNReal BigOperators ComplexConjugate
namespace Cyclic.Orders.Review
set_option autoImplicit false

variable {s d N : ℕ} [NeZero N]

/-- Haar probability on each finite variable. A vertex is the subset of
directions in which its bit is one. -/
def moment (s : ℕ) (f : ZMod N → ℂ) : ℂ :=
  𝔼 h : Fin s → ZMod N, 𝔼 x : ZMod N, ∏ w : Finset (Fin s),
    if w.card % 2 = 0 then f (x + ∑ i ∈ w, h i)
    else conj (f (x + ∑ i ∈ w, h i))

theorem moment_eq (hs : 0 < s) (f : ZMod N → ℂ) :
    moment s f = ((Gowers.U s f ^ (2^s) : ℝ) : ℂ) :=
  (Gowers.U_pow hs f).symm

theorem threshold_iff (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) (f : ZMod N → ℂ) :
    δ ^ (2^s) ≤ (moment s f).re ↔ δ ≤ Gowers.U s f := by
  rw [moment_eq hs, Complex.ofReal_re]
  exact pow_le_pow_iff_left₀ hδ.le (Gowers.U_nonneg _ _) (by positivity)

theorem constant_one (s : ℕ) (N : ℕ) [NeZero N] :
    moment s (fun _ : ZMod N => (1 : ℂ)) = 1 := by
  simp [moment]

/-- If the point starts in a filtration layer, box reduction leaves it
there. In the lower weights the change of coordinates is an integer. -/
theorem box_in_layer (G : Nil.Model d) (j : ℕ) {x y : Nil.Vec d}
    (hx : G.level j x) (he : G.EquivMod x y) (hy : Nil.InBox y) :
    G.level j y := by
  intro i hi
  obtain ⟨b, hb, rfl⟩ := Nil.Model.equiv_iff.mp he
  have h := G.mul_low hx (G.level_one b) i (by omega)
  obtain ⟨z, hz⟩ := hb i
  rw [hx i hi, zero_add, hz] at h
  have lo : (0 : ℝ) ≤ z := by rw [← h]; exact (hy i).1
  have up : (z : ℝ) < 1 := by rw [← h]; exact (hy i).2
  have lo' : (0 : ℤ) ≤ z := by exact_mod_cast lo
  have up' : z < 1 := by exact_mod_cast up
  simpa only [show z = 0 by omega, Int.cast_zero] using h

/-- Rationality of the filtration as a statement about the quotients. -/
theorem layer_compact (G : Nil.Model d) (j : ℕ) :
    CompactSpace (G.filtration j ⧸ G.lattice.comap (G.filtration j).subtype) := by
  let K := G.filtration j
  let Γ := G.lattice.comap K.subtype
  let p : K → K ⧸ Γ := QuotientGroup.mk
  let B₀ : Set (Nil.Vec d) := Set.Icc 0 1
  let B : Set G.Point := B₀
  let C : Set K := Subtype.val ⁻¹' B
  have hB : IsCompact B := isCompact_Icc (a := (0 : Nil.Vec d)) (b := 1)
  have hC : IsCompact C :=
    (G.filtration_closed j).isClosedEmbedding_subtypeVal.isCompact_preimage hB
  have cover : p '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨y, he, hy⟩ := G.fundamental (G.ofVec.symm x.val)
    have hj : G.ofVec y ∈ K := box_in_layer G j x.property he hy
    refine ⟨⟨G.ofVec y, hj⟩, ?_, ?_⟩
    · exact ⟨fun i => (hy i).1, fun i => (hy i).2.le⟩
    · exact QuotientGroup.eq.mpr he.symm
  have h := hC.image (show Continuous p from QuotientGroup.continuous_mk)
  rw [cover] at h
  exact ⟨h⟩

theorem distinct_cosets (G : Nil.Model d) (a : G.Point)
    (h : ∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) :
    Function.Injective (fun x : ZMod N => (QuotientGroup.mk (a ^ x.val) : G.Space)) := by
  have sep (i j : ZMod N) (lt : i.val < j.val)
      (eq : (QuotientGroup.mk (a ^ i.val) : G.Space) = QuotientGroup.mk (a ^ j.val)) :
      False := by
    apply h (j.val-i.val) (Nat.sub_pos_of_lt lt) (lt_of_le_of_lt (Nat.sub_le _ _) j.val_lt)
    have hmem := QuotientGroup.eq.mp eq
    rw [show a ^ j.val = a ^ i.val * a ^ (j.val - i.val) by
      rw [← pow_add, Nat.add_sub_of_le lt.le], inv_mul_cancel_left] at hmem
    exact hmem
  intro x y hxy
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact (sep _ _ hlt hxy).elim
  · exact ZMod.val_injective N heq
  · exact (sep _ _ hgt hxy.symm).elim

/-- The upper bound with a uniform threshold budget and an injective orbit. -/
theorem sharp_dimension (s : ℕ) (hs : 2 ≤ s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ^ (2^s) ≤ (moment s f).re →
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
          (∀ j, CompactSpace (G.filtration j ⧸ G.lattice.comap (G.filtration j).subtype)) ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧
          Function.Injective (fun x : ZMod N => (QuotientGroup.mk (a ^ x.val) : G.Space)) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L : ℝ) ≤ B δ ∧
          (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨C,B,hC,hB,H⟩ := optimal s hs
  refine ⟨C,B,hC,hB,?_⟩
  intro N _ δ hδ f hf h
  obtain ⟨d,hd,G,hstep,hG,hr,hp,a,ha,hm,H'⟩ :=
    H N δ hδ f hf ((threshold_iff (by omega) hδ f).mp h)
  exact ⟨d,hd,G,hstep,hG,layer_compact G,hr,hp,a,ha,distinct_cosets G a hm,H'⟩

/-- The least exponent uses the same raw cube threshold. The correlation
and all competitor budgets are chosen before the modulus and the input. -/
theorem sharp_exponent (s : ℕ) (hs : 2 ≤ s) :
    IsLeast {e : ℝ | ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η ∧
        ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          δ ^ (2^s) ≤ (moment s f).re →
          ∃ d : ℕ, (d : ℝ) ≤ C * Real.logb 2 (2/δ)^e ∧ ∃ v : ZMod N → ℂ,
            Nil.Malcev.External d k M L v ∧ η ≤ ‖𝔼 x, f x * conj (v x)‖}
      ((s-2:ℕ):ℝ) := by
  have hmain := Nil.Malcev.minimum s hs
  unfold Nil.Malcev.Attainable at hmain
  convert hmain using 1
  ext e
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun δ =>
    imp_congr_right fun hδ => ?_
  simp only [threshold_iff (show 0 < s by omega) hδ]

#print axioms constant_one
#print axioms layer_compact
#print axioms distinct_cosets
#print axioms sharp_dimension
#print axioms sharp_exponent
end Cyclic.Orders.Review
end
