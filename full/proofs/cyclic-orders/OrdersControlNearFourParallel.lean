import OrdersControlNearFourMetric
import OrdersNearFourBlockDefs
import OrdersApexEmbedProduct
import OrdersPartnersQuantProduct

/-! Compile a family of synchronized blocks in an interleaved product.
At any given pair of evaluation points the factor attaining the largest
old distance controls the readout. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Interleaved
variable {ι : Type} [Fintype ι] {d e : ι → ℕ} (G : ∀ i, Model (d i)) (J : ∀ i, Model (e i))
  {p N n D : ℕ} [NeZero p] [NeZero N] {B L : ℝ}

lemma projection_power (v : ∀ i, Vec (e i)) (i : ι) (n : ℕ) :
    read J ((model J).pow (pack J v) n) i = (J i).pow (v i) n := by
  have he := (projection J i).pow (pack J v) n
  change read J _ i = (J i).pow (read J (pack J v) i) n at he
  rwa [read_pack] at he

lemma projection_dist (v : ∀ i, Vec (e i)) (i : ι) (x y : ZMod N) :
    (J i).dist ((J i).orbit (v i) x) ((J i).orbit (v i) y) ≤
      (model J).dist ((model J).orbit (pack J v) x) ((model J).orbit (pack J v) y) := by
  simpa only [Model.orbit,projection_power] using
    distance J ((model J).orbit (pack J v) x) ((model J).orbit (pack J v) y) i

variable [Nonempty ι]

omit [NeZero p] in
lemma image_pair (u : ∀ i, ZMod p → Vec (d i)) (v : ∀ i, Vec (e i))
    (t : ZMod N) (q : ℕ) (hb : 0 ≤ B) (_hl : 0 ≤ L) (hn : 2*L ≤ (2:ℝ)^n)
    (h : ∀ i, BlockReads (G i) (J i) B L (u i) t q (v i))
    (g : ZMod p → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : ∀ x y δ, 0 ≤ δ → (∀ i, (G i).dist (u i x) (u i y) ≤ δ) → ‖g x-g y‖ ≤ B*δ)
    (x y : ZMod N) :
    |Gowers.cutoff (x-t)| * ‖g (blockIndex p t q x) - g (blockIndex p t q y)‖ ≤
      (2:ℝ)^n * (model J).dist ((model J).orbit (pack J v) x) ((model J).orbit (pack J v) y) := by
  let a := blockIndex p t q x
  let b := blockIndex p t q y
  let r := fun i => (G i).dist (u i a) (u i b)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hp := (G i).dist_nonneg (u i a) (u i b)
  have h₂ : ‖g a - g b‖ ≤ 2 * min 1 (B * r i) := by
    rw [min_def]
    split
    · simpa using (norm_sub_le_of_le (hg a) (hg b)).trans (by norm_num : (1:ℝ)+1 ≤ 2*1)
    have hh := hd a b (r i) hp (fun j => hi j (Finset.mem_univ j))
    exact hh.trans (le_mul_of_one_le_left (mul_nonneg hb hp) (by norm_num))
  refine (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (BlockReads.metric (h i) hb x y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hn (projection_dist J v i x y) ((J i).dist_nonneg _ _) (by positivity)

theorem assemble (u : ∀ i, ZMod p → Vec (d i)) (hu : ∀ i, (G i).Polynomial (u i))
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hn : 2*L ≤ (2:ℝ)^n)
    (hD : (∑ i, e i) ≤ D)
    (hs : ∀ i, (J i).step = 3)
    (hr : ∀ i, (J i).Rationality 1) (hp : ∀ i, (J i).PresentationHeight 1)
    (h : ∀ i, UniformBlock (G i) (J i) B L)
    (g : ZMod p → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : ∀ x y δ, 0 ≤ δ → (∀ i, (G i).dist (u i x) (u i y) ≤ δ) → ‖g x-g y‖ ≤ B*δ) :
    Block D n g := by
  intro N _ t q
  choose v hv hmin hread using fun i => h i (hu i) t q
  obtain ⟨h₁,h₂⟩ := unit_heights J hr hp
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨_,(dim_eq e).le.trans hD,model J,common_step J hs,(model J).realized h₁ h₂,
    pack J v,?_,?_,fun x y => ⟨?_,image_pair G J u v t q.val hb hl hn hread g hg hd x y⟩⟩
  · rw [Model.Linear,integral_iff]
    intro j
    rw [projection_power]
    exact hv j
  · intro l hl' hN hmem
    have hh := (integral_iff J _).mp hmem i
    rw [projection_power] at hh
    exact hmin i _ hl' hN hh
  exact (BlockReads.cutoff (hread i) hb x y).trans (mul_le_mul (by linarith)
    (projection_dist J v i x y) ((J i).dist_nonneg _ _) (by positivity))

#print axioms assemble
end Clock
end Cyclic.Orders.NearFour
end
