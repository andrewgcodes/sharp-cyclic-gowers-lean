import ControlPolar

/-! From basis evaluations to norm estimates and changes on a box. -/
noncomputable section
namespace Cyclic.Control
open Coord
set_option autoImplicit false
variable {d : ℕ} {D A R S T δ : ℝ}

lemma basis_expansion (x : Vec d) : (∑ i, x i • e i) = x := by
  ext j
  simp [Finset.sum_apply,e,axis,mul_ite]

lemma Lin.bound {f : Vec d → ℝ} (hf : Lin f) (hd : (d : ℝ) ≤ D) (hA : 0 ≤ A)
    (he : ∀ i, ‖f (e i)‖ ≤ A) {x : Vec d} (hx : ‖x‖ ≤ R) :
    ‖f x‖ ≤ D * (R * A) := by
  have hs : f x = ∑ i, x i * f (e i) := by
    let L := IsLinearMap.mk' f hf.linear
    change L x = ∑ i, x i • L (e i)
    simpa only [basis_expansion,map_smul] using (map_sum L (fun i => x i • e i) Finset.univ)
  have hR := (norm_nonneg x).trans hx
  rw [hs]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (mul_nonneg hR hA))
  apply norm_sum_fin
  intro i
  rw [norm_mul]
  exact mul_le_mul ((norm_le_pi_norm x i).trans hx) (he i) (norm_nonneg _) hR

/-- Independent radii let the difference occupy any one slot. -/
def Bi.Estimate (b : Fn d) (K : ℝ) : Prop :=
  ∀ {x y : Vec d} {r s : ℝ}, ‖x‖ ≤ r → ‖y‖ ≤ s → ‖b x y‖ ≤ K * r * s

def Tri.Estimate (t : Fn₃ d) (K : ℝ) : Prop :=
  ∀ {x y z : Vec d} {r s u : ℝ}, ‖x‖ ≤ r → ‖y‖ ≤ s → ‖z‖ ≤ u → ‖t x y z‖ ≤ K * r * s * u

lemma Bi.estimate {b : Fn d} (hb : Bi b) (hd : (d : ℝ) ≤ D) (hD : 1 ≤ D) (hA : 0 ≤ A)
    (he : ∀ i j, ‖b (e i) (e j)‖ ≤ A) : Bi.Estimate b (D^3 * A) := by
  intro x y r s hx hy
  have hr := (norm_nonneg x).trans hx
  have hs := (norm_nonneg y).trans hy
  have hd0 := zero_le_one.trans hD
  calc
    _ ≤ D * (r * (D * (s * A))) :=
      (hb.fst y).bound hd (by positivity) (fun i => (hb.snd (e i)).bound hd hA (he i) hy) hx
    _ = D^2 * A * r * s := by ring
    _ ≤ D^3 * A * r * s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by decide : 2 ≤ 3)) hA) hr) hs

lemma Tri.estimate {t : Fn₃ d} (ht : Tri t) (hd : (d : ℝ) ≤ D) (hA : 0 ≤ A)
    (he : ∀ i j k, ‖t (e i) (e j) (e k)‖ ≤ A) : Tri.Estimate t (D^3 * A) := by
  intro x y z r s u hx hy hz
  have hs := (norm_nonneg y).trans hy
  have hu := (norm_nonneg z).trans hz
  have hd0 := (Nat.cast_nonneg d).trans hd
  calc
    _ ≤ D * (r * (D * (s * (D * (u * A))))) := by
      apply (ht.fst y z).bound hd (by positivity) _ hx
      intro i
      apply (ht.snd (e i) z).bound hd (by positivity) _ hy
      intro j
      exact (ht.thd (e i) (e j)).bound hd hA (he i j) hz
    _ = D^3 * A * r * s * u := by ring

variable {x y z x' y' z' : Vec d} {K : ℝ}

lemma Bi.diff {b : Fn d} (hb : Bi b) (he : Bi.Estimate b K) (hK : 0 ≤ K)
    (hR : 1 ≤ R) (hx' : ‖x'‖ ≤ R) (hy : ‖y‖ ≤ R)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) :
    ‖b x y - b x' y'‖ ≤ 2 * (K * R^2 * δ) := by
  have h₁ : b (x - x') y = b x y - b x' y := (hb.fst y).sub x x'
  have h₂ : b x' (y - y') = b x' y - b x' y' := (hb.snd x').sub y y'
  have h : b x y - b x' y' = b (x - x') y + b x' (y - y') := by rw [h₁,h₂]; ring
  have hδ := (norm_nonneg _).trans dx
  rw [h]
  calc
    _ ≤ K * δ * R + K * R * δ := norm_add_le_of_le (he dx hy) (he hx' dy)
    _ = 2 * (K * R * δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by decide : (2 : ℕ) ≠ 0)) hK) hδ)
      (by norm_num)

lemma Tri.diff {t : Fn₃ d} (ht : Tri t) (he : Tri.Estimate t K)
    (hx' : ‖x'‖ ≤ R) (hy : ‖y‖ ≤ R) (hy' : ‖y'‖ ≤ R) (hz : ‖z‖ ≤ R)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (dz : ‖z - z'‖ ≤ δ) :
    ‖t x y z - t x' y' z'‖ ≤ 3 * (K * R^2 * δ) := by
  have h₁ : t (x - x') y z = t x y z - t x' y z := (ht.fst y z).sub x x'
  have h₂ : t x' (y - y') z = t x' y z - t x' y' z := (ht.snd x' z).sub y y'
  have h₃ : t x' y' (z - z') = t x' y' z - t x' y' z' := (ht.thd x' y').sub z z'
  have h : t x y z - t x' y' z' =
      t (x - x') y z + t x' (y - y') z + t x' y' (z - z') := by rw [h₁,h₂,h₃]; ring
  rw [h]
  calc
    _ ≤ K * δ * R * R + K * R * δ * R + K * R * R * δ :=
      norm_add_le_of_le (norm_add_le_of_le (he dx hy hz) (he hx' dy hz)) (he hx' hy' dz)
    _ = _ := by ring

#print axioms Bi.estimate
#print axioms Tri.estimate
#print axioms Bi.diff
#print axioms Tri.diff
end Cyclic.Control
