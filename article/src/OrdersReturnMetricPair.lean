import OrdersCoefficientsLocal

/-! Common-input linear algebra for a single pair. Express the palette
coordinate on actual samples. Subtracting the same combination in the
other three roles eliminates its readout without a height assumption. -/

noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Coefficients Short Network.RankBound Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {L d e j k t : ℕ} {I V : Type} [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {A : Finset V}

lemma pair_bound (hL : 2 ≤ L) : L + L^30 + 1 ≤ L^32 := by
  have h := Nat.le_self_pow (by decide : 30 ≠ 0) L
  have h' : L^30 * 4 ≤ L^32 := by
    rw [show 32 = 30+2 from rfl,pow_add]
    exact Nat.mul_le_mul_left _ (show 4 ≤ L^2 from Nat.pow_le_pow_left hL 2)
  omega

lemma pair_small (hL : 2 ≤ L) (hk : k ≤ L) (u : Fin k ↪ I)
    {a : Fin k → ℚ} (ha : SmallVec (2^(L^6)) a)
    {X : I → Fin d → ℚ} (hx : ∀ i, SmallVec (2^L) (X i)) (i : I) :
    SmallVec (2^(L^32)) (X i - ∑ j, a j • X (u j)) := by
  have h6 : L ≤ L^6 := Nat.le_self_pow (by decide) _
  have hh := std_combo (hL.trans h6) (hk.trans h6) ha (fun j => X (u j))
    (fun _ => (hx _).bits_mono h6)
  rw [← pow_mul] at hh
  rw [sub_eq_add_neg]
  have hu : RBox L (std d) (X i) := (standard _).mpr (hx i)
  have hv : RBox (L^30) (std d) (∑ j, a j • X (u j)) := (standard _).mpr hh
  exact (standard _).mp ((hu.add hv.neg).mono (pair_bound hL))

lemma pair_thick (hB : Lift.Stable B) (hL : 2 ≤ L) (hk : k ≤ L) (u : Fin k ↪ I)
    {a : Fin k → ℚ} (ha : SmallVec (2^(L^6)) a)
    {P : Fin j → V} {f : I → V}
    (hf : ∀ i, Thick B t (RBox L P) (f i)) (i : I) :
    Thick B (L^32*t) (RBox (L^32) P) (f i - ∑ j, a j • f (u j)) := by
  have h6 : L ≤ L^6 := Nat.le_self_pow (by decide) _
  have hh := combo_thick (P := P) hB (hL.trans h6) (hk.trans h6) ha
    (f := fun j => f (u j)) (fun j => (hf (u j)).mono le_rfl (fun _ h => h.mono h6))
  rw [← pow_mul] at hh
  refine (thick_diff (hf i) hh).mono ?_ (fun _ h => h.mono (pair_bound hL))
  rw [add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by have := pair_bound hL; omega)

lemma pair_columns (hL : 2 ≤ L) (hd : d ≤ L) (hk : k ≤ L) (u : Fin k ↪ I)
    (D : (Fin e → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (hD : ∀ x, SmallVec (2^L) x → SmallVec (2^(L^6)) (D x))
    {X : I → Fin d → ℚ} (hx : ∀ i, SmallVec (2^L) (X i))
    {M : (Fin d → ℚ) →ₗ[ℚ] V} (hm : Columns L A M) :
    Columns (L^32) A ((Fintype.linearCombination ℚ (fun i => M (X (u i)))).comp D) := by
  intro i
  have h6 : L ≤ L^6 := Nat.le_self_pow (by decide) _
  have h56 : L^5 ≤ L^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs : SmallVec (2^L) (Pi.single i 1 : Fin e → ℚ) :=
    (standard _).mp (Short.box_column (by positivity : 0 < 2^L) (std e) i)
  have h := Uses.combo (hL.trans h6) (hk.trans h6) (hD _ hs)
    (f := fun i => M (X (u i))) (fun i => (hm.eval hL hd (hx _)).mono h56)
  rw [← pow_mul] at h
  rw [LinearMap.comp_apply,Fintype.linearCombination_apply]
  exact h.mono (Nat.pow_le_pow_right (by omega) (by decide))

lemma pair_eliminate (M₁ M₂ M₃ : (Fin d → ℚ) →ₗ[ℚ] V) (N : (Fin e → ℚ) →ₗ[ℚ] V)
    (X Y Z : I → Fin d → ℚ) (T : I → Fin e → ℚ) (i : I)
    (u : Fin k ↪ I) (a : Fin k → ℚ) (h : ∑ j, a j • T (u j) = T i) :
    M₁ (X i - ∑ j, a j • X (u j)) + M₂ (Y i - ∑ j, a j • Y (u j)) -
        M₃ (Z i - ∑ j, a j • Z (u j)) =
      M₁ (X i)+M₂ (Y i)-M₃ (Z i)-N (T i) -
        ∑ j, a j • (M₁ (X (u j))+M₂ (Y (u j))-M₃ (Z (u j))-N (T (u j))) := by
  have hn := congrArg N h
  simp only [map_sum,map_smul] at hn
  simp only [map_sub,map_sum,map_smul,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib,hn]
  abel

theorem pair_explicit : LocalPairAt 32 := by
  intro L d e j k t u K hL hd he V I _ _ B hB A P W M₁ M₂ M₃ N hm X Y Z T hx hy hz ht h hg
  obtain ⟨r,hr,v,D,hD,hv⟩ := basis_map hL he T ht
  refine ⟨_,pair_columns hL hd (hr.trans he) v D hD hx hm,fun i => ?_⟩
  let a := D (T i)
  have ha : SmallVec (2^(L^6)) a := hD _ (ht i)
  have hh := pair_thick hB hL (hr.trans he) v ha h i
  rw [← pair_eliminate M₁ M₂ M₃ N X Y Z T i v a (hv _ (Submodule.subset_span ⟨i,rfl⟩))] at hh
  have hw := hg _ _ _ (pair_small hL (hr.trans he) v ha hx i)
    (pair_small hL (hr.trans he) v ha hy i) (pair_small hL (hr.trans he) v ha hz i) hh
  rw [map_sub,map_sum] at hw
  simpa only [LinearMap.comp_apply,Fintype.linearCombination_apply,map_smul,a] using hw

theorem one_pair : ∃ C : ℕ, 1 ≤ C ∧ LocalPairAt C := ⟨32,by decide,pair_explicit⟩

#print axioms one_pair
end Cyclic.Orders.Return.Metric
end
