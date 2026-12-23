import SharpCoordSynth

/-!
# Fourier selection and projection on grids
No primeness or surjectivity hypothesis is needed for the projection identities.
The average is along the image of an arbitrary additive endomorphism.
-/
noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p d : ℕ} [NeZero p] {A : Endo p d} {X : Finset (Z d)} {k : Z d}

lemma avg_le (A : Endo p d) {f : Grid p d → ℂ} {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : Grid p d) : ‖avg A f x‖ ≤ B :=
  (RCLike.norm_expect_le (K := ℂ) (f := fun t => f (x + A t))).trans
    (expect_le univ_nonempty (fun _ _ => hf _))

theorem hat_avg (ha : kills A X) (hk : k ∈ X) (f : Grid p d → ℂ) :
    hat (avg A f) k = hat f k := by
  simp only [hat,avg,expect_mul]
  rw [expect_comm]
  have he (t : Grid p d) :
      (𝔼 x, f (x + A t) * conj (phase k x)) = 𝔼 x, f x * conj (phase k x) := by
    refine Fintype.expect_equiv (Equiv.addRight (A t)) _ _ (fun x => ?_)
    simp only [Equiv.coe_addRight,phase_add,ha _ hk,mul_one]
  simp only [he,Fintype.expect_const]

theorem hat_le_avg (ha : kills A X) (hk : k ∈ X) (f : Grid p d → ℂ) :
    ‖hat f k‖^2 ≤ 𝔼 x, ‖avg A f x‖^2 := by
  rw [← hat_avg ha hk,hat_eq,← parseval]
  exact single_le_sum (f := fun j => ‖gridHat (avg A f) j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ _)

theorem mass_hat_le_avg (hs : honest p (diff X)) (ha : kills A X) (f : Grid p d → ℂ) :
    mass (hat f) X ≤ 𝔼 x, ‖avg A f x‖^2 := by
  have hi : Set.InjOn (red p) X := fun _ hk _ hl => (red_inj hs hk hl).mp
  rw [← parseval]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (X.image (red p)))
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl (fun i hi => by rw [← hat_eq,hat_avg ha hi f]))

theorem projected_U2 (ha : kills A X) (hk : k ∈ X) (f : Grid p d → ℂ) :
    ‖hat f k‖ ≤ Gowers.U 2 (avg A f) := by
  rw [← hat_avg ha hk]
  exact hat_le_U2 _ _

theorem avg_delta (A : Endo p d) (f : Grid p d → ℂ) :
    (𝔼 z, 𝔼 x, Gowers.delta (A z) f x) =
      (↑(𝔼 x, ‖avg A f x‖^2) : ℂ) := by
  have he (x : Grid p d) : (↑(‖avg A f x‖^2) : ℂ) =
      𝔼 z, 𝔼 t, Gowers.delta (A z) f (x + A t) := by
    simpa only [avg,Gowers.delta,map_add,add_assoc] using
      (Gowers.expect_sq (fun t => f (x + A t))).symm
  rw [Complex.ofReal_expect]
  simp only [he]
  conv => rhs; rw [expect_comm]
  apply expect_congr rfl
  intro z _
  have ht (t : Grid p d) :
      (𝔼 x, Gowers.delta (A z) f (x+A t)) = 𝔼 x, Gowers.delta (A z) f x :=
    Fintype.expect_equiv (Equiv.addRight (A t)) _ _ (fun _ => rfl)
  rw [expect_comm]
  simp only [ht,Fintype.expect_const]

omit [NeZero p] in
lemma delta_comm (a b : Grid p d) (f : Grid p d → ℂ) :
    Gowers.delta a (Gowers.delta b f) = Gowers.delta b (Gowers.delta a f) := by
  funext x
  simp only [Gowers.delta,map_mul,Complex.conj_conj,add_assoc,add_comm a b]
  ring

lemma U2_cube (f : Grid p d → ℂ) :
    (↑(Gowers.U 2 f^4) : ℂ) = 𝔼 a, 𝔼 b, 𝔼 x, Gowers.delta a (Gowers.delta b f) x := by
  change (↑(Gowers.U (1+1) f ^ (2^(1+1))) : ℂ) = _
  rw [Gowers.U_succ (d := 1) (by decide),Complex.ofReal_expect]
  conv => rhs; rw [expect_comm]
  refine expect_congr rfl (fun b _ => ?_)
  rw [Gowers.U_one]
  exact (Gowers.expect_sq (Gowers.delta b f)).symm

theorem avg_U2 (A : Endo p d) (f : Grid p d → ℂ) :
    (𝔼 z, Gowers.U 2 (Gowers.delta (A z) f)^4) =
      𝔼 a, 𝔼 b, 𝔼 x, ‖avg A (Gowers.delta a (Gowers.delta b f)) x‖^2 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_expect,Complex.ofReal_expect]
  simp only [U2_cube]
  conv => lhs; rw [expect_comm]
  apply expect_congr rfl
  intro a _
  rw [expect_comm,Complex.ofReal_expect]
  apply expect_congr rfl
  intro b _
  rw [← avg_delta]
  apply expect_congr rfl
  intro z _
  rw [delta_comm b (A z),delta_comm a (A z)]

lemma avg_U2_lower (A : Endo p d) (f : Grid p d → ℂ) (hs : honest p (diff X))
    (ha : kills A X) :
    (𝔼 a, 𝔼 b, mass (hat (Gowers.delta a (Gowers.delta b f))) X) ≤
      𝔼 z, Gowers.U 2 (Gowers.delta (A z) f)^4 := by
  rw [avg_U2]
  exact expect_le_expect (fun _ _ => expect_le_expect (fun _ _ => mass_hat_le_avg hs ha _))

#print axioms hat_avg
#print axioms hat_le_avg
#print axioms avg_delta
#print axioms avg_U2
#print axioms avg_U2_lower
end Cyclic.Sharp
