import SharpCoordGrid

/-! Synthesis on a finite set of integral frequencies. Honest reduction of
its difference set suffices for all coefficient identities. The support bound
for derivatives does not require honest reduction. -/
noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {d p : ℕ} [NeZero p] {S : Finset (Z d)} {c : Poly d} {k : Z d}

lemma gridHat_synth (p : ℕ) [NeZero p] (S : Finset (Z d)) (c : Poly d) (a : Grid p d) :
    gridHat (synth p S c) a = ∑ k ∈ S, if red p k = a then c k else 0 := by
  simp only [gridHat,synth,phase,sum_mul,mul_assoc,expect_sum_comm,← mul_expect,
    char_orthogonal,mul_ite,mul_one,mul_zero]

theorem hat_synth (hs : honest p (diff S)) (c : Poly d) (hk : k ∈ S) :
    hat (synth p S c) k = c k := by
  rw [hat_eq,gridHat_synth]
  refine (sum_congr rfl (g := fun i => if i = k then c i else 0) (fun i hi => ?_)).trans
    (by simp [hk])
  simp only [red_inj hs hi hk]

lemma gridHat_synth_zero (c : Poly d) {a : Grid p d} (ha : a ∉ S.image (red p)) :
    gridHat (synth p S c) a = 0 := by
  rw [gridHat_synth]
  exact sum_eq_zero (fun k hk => if_neg (fun h => ha (mem_image.mpr ⟨k,hk,h⟩)))

theorem sum_synth (hs : honest p (diff S)) (c : Poly d) {R : Type} [AddCommMonoid R]
    (F : Grid p d → ℂ → R) (hF : ∀ a, F a 0 = 0) :
    ∑ a, F a (gridHat (synth p S c) a) = ∑ k ∈ S, F (red p k) (c k) := by
  have hi : Set.InjOn (red p) S := fun _ hk _ hl => (red_inj hs hk hl).mp
  rw [← sum_subset (subset_univ (S.image (red p))) (fun a _ ha => by
    rw [gridHat_synth_zero c ha,hF]),sum_image hi]
  exact sum_congr rfl (fun k hk => by rw [← hat_eq,hat_synth hs c hk])

theorem parseval_synth (hs : honest p (diff S)) (c : Poly d) :
    mass c S = 𝔼 x, ‖synth p S c x‖^2 := by
  rw [← parseval]
  exact (sum_synth hs c (fun _ z => ‖z‖^2) (by simp)).symm

theorem U2_synth (hs : honest p (diff S)) (c : Poly d) :
    Gowers.U 2 (synth p S c)^4 = ∑ k ∈ S, ‖c k‖^4 := by
  rw [U2_fourth]
  exact sum_synth hs c (fun _ z => ‖z‖^4) (by simp)

theorem mass_le (hs : honest p (diff S)) {B : ℝ} (hf : ∀ x, ‖synth p S c x‖ ≤ B) :
    mass c S ≤ B^2 := by
  rw [parseval_synth hs]
  exact expect_le univ_nonempty (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) _)

theorem mass_le_one (hs : honest p (diff S)) (hf : ∀ x, ‖synth p S c x‖ ≤ 1) :
    mass c S ≤ 1 := by simpa only [one_pow] using mass_le hs hf

theorem autocorr_synth (hs : honest p (diff S)) (c : Poly d) (t : Grid p d) :
    Gowers.autocorr (synth p S c) t = ∑ k ∈ S, (↑(‖c k‖^2) : ℂ) * phase k t := by
  rw [autocorr_expansion]
  exact sum_synth hs c (fun a z => (↑(‖z‖^2) : ℂ)*char a t) (by simp)

theorem delta_mean_synth (hs : honest p (diff S)) (c : Poly d) (t : Grid p d) :
    (𝔼 x, Gowers.delta t (synth p S c) x) = ∑ k ∈ S, (↑(‖c k‖^2) : ℂ) * conj (phase k t) := by
  rw [delta_expansion]
  exact sum_synth hs c (fun a z => (↑(‖z‖^2) : ℂ)*conj (char a t)) (by simp)

/-- Coefficients at colliding differences are added together. -/
def derivCoeff (S : Finset (Z d)) (c : Poly d) (h : Grid p d) (m : Z d) : ℂ :=
  ∑ q ∈ S ×ˢ S with q.1 - q.2 = m, c q.1 * conj (c q.2 * phase q.2 h)

lemma regroup {ι : Type} (I : Finset ι) (f : ι → Z d) (v : ι → ℂ)
    (h : ∀ i ∈ I, f i ∈ S) (x : Grid p d) :
    (∑ i ∈ I, v i * phase (f i) x) =
      synth p S (fun a => ∑ i ∈ I with f i = a, v i) x := by
  rw [← sum_fiberwise_of_maps_to h (fun i => v i * phase (f i) x),synth]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem delta_synth_eq (S : Finset (Z d)) (c : Poly d) (h : Grid p d) :
    Gowers.delta h (synth p S c) = synth p (diff S) (derivCoeff S c h) := by
  funext x
  have hm : ∀ q ∈ S ×ˢ S, q.1 - q.2 ∈ diff S := fun q hq =>
    sub_mem_sub (mem_product.mp hq).1 (mem_product.mp hq).2
  refine Eq.trans ?_ (regroup (S := diff S) (S ×ˢ S) (fun q => q.1-q.2)
    (fun q => c q.1 * conj (c q.2 * phase q.2 h)) hm x)
  rw [sum_product,Gowers.delta,synth,synth,map_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [phase_add,phase_sub_left,map_mul]
  ring

theorem delta_synth (S : Finset (Z d)) (c : Poly d) (h : Grid p d) :
    ∃ b, Gowers.delta h (synth p S c) = synth p (diff S) b :=
  ⟨_,delta_synth_eq _ _ _⟩

theorem delta_delta_synth (S : Finset (Z d)) (c : Poly d) (h k : Grid p d) :
    ∃ b, Gowers.delta h (Gowers.delta k (synth p S c)) = synth p (diff (diff S)) b := by
  rw [delta_synth_eq]
  exact delta_synth _ _ _

theorem peak_synth (hs : honest p (diff S)) (hf : ∀ x, ‖synth p S c x‖ ≤ 1) (hne : S.Nonempty) :
    ∃ k ∈ S, Gowers.U 2 (synth p S c)^4 ≤ ‖hat (synth p S c) k‖^2 := by
  obtain ⟨k,hk,hm⟩ := exists_max_image S (fun i => ‖c i‖) hne
  refine ⟨k,hk,?_⟩
  rw [hat_synth hs c hk,U2_synth hs]
  calc
    _ ≤ ∑ i ∈ S, ‖c k‖^2 * ‖c i‖^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i hi) _)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (mass_le_one hs hf)

#print axioms hat_synth
#print axioms parseval_synth
#print axioms U2_synth
#print axioms delta_synth
#print axioms delta_delta_synth
#print axioms peak_synth
end Cyclic.Sharp
