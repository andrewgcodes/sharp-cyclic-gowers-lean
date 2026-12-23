import OrdersDefs

/-! Relative entropy duality on a finite support. Applying the slot
contraction to an exponential tilt of the joint law bounds its log
moment generating function by the two marginal ones. -/
noncomputable section
namespace Cyclic.Orders.Scalar
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

def partition (p : Law Ω) (F : Ω → ℝ) : ℝ := p.avg (fun x => Real.exp (F x))

lemma partition_pos (p : Law Ω) (F : Ω → ℝ) : 0 < partition p F := by
  have h : ∃ x, 0 < p.mass x := by
    by_contra! he
    have ht := sum_nonpos (s := univ) (fun x _ => he x)
    rw [p.total] at ht
    exact one_pos.not_ge ht
  obtain ⟨x,hx⟩ := h
  exact sum_pos' (fun y _ => mul_nonneg (p.nn y) (Real.exp_pos _).le)
    ⟨x,mem_univ _,mul_pos hx (Real.exp_pos _)⟩

def tilt (p : Law Ω) (F : Ω → ℝ) : Law Ω where
  mass x := p.mass x * Real.exp (F x) / partition p F
  nn x := div_nonneg (mul_nonneg (p.nn x) (Real.exp_pos _).le) (partition_pos _ _).le
  total := by rw [← sum_div]; exact div_self (partition_pos p F).ne'

lemma tilt_support (p : Law Ω) (F : Ω → ℝ) (x : Ω) :
    0 < (tilt p F).mass x ↔ 0 < p.mass x := by
  change 0 < p.mass x * Real.exp (F x) / partition p F ↔ _
  rw [lt_div_iff₀ (partition_pos p F),zero_mul]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

lemma tilt_sublaw (p : Law Ω) (F : Ω → ℝ) : sublaw (tilt p F) p :=
  fun x => (tilt_support p F x).mp

lemma map_sublaw {μ : Law Ω} (h : sublaw μ ν) (Y : Ω → H) :
    sublaw (μ.map Y) (ν.map Y) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (μ.map_support Y y).mp hy
  exact (ν.map_support Y _).mpr ⟨x,h x hx,rfl⟩

lemma tilt_KL {μ : Law Ω} (h : sublaw μ ν) (F : Ω → ℝ) :
    μ.KL (tilt ν F) = μ.KL ν - μ.avg F + Real.log (partition ν F) := by
  have he : μ.avg (fun x => -Real.log ((tilt ν F).mass x)) =
      μ.avg (fun x => -Real.log (ν.mass x) - F x + Real.log (partition ν F)) := by
    apply μ.avg_congr
    intro x hx
    have hn := h x hx
    change -Real.log (ν.mass x * Real.exp (F x) / partition ν F) = _
    rw [Real.log_div (mul_pos hn (Real.exp_pos _)).ne' (partition_pos _ _).ne',
      Real.log_mul hn.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [Law.KL,he,Law.avg_add,Law.avg_sub,Law.avg_const,Law.KL]
  ring

lemma tilt_lower {μ : Law Ω} (h : sublaw μ ν) (F : Ω → ℝ) :
    μ.avg F - Real.log (partition ν F) ≤ μ.KL ν := by
  have hk := μ.KL_nonneg (tilt ν F) (fun x hx => (tilt_support ν F x).mpr (h x hx))
  rw [tilt_KL h] at hk
  linarith

lemma tilt_identity (ν : Law Ω) (F : Ω → ℝ) :
    (tilt ν F).KL ν = (tilt ν F).avg F - Real.log (partition ν F) := by
  have he := tilt_KL (tilt_sublaw ν F) F
  have hh (μ : Law Ω) : μ.KL μ = 0 := sub_self μ.H
  rw [hh] at he
  linarith

theorem contract_exp (h : Contract ν X α) (ha : 0 ≤ α) {i j : Fin m} (hij : i ≠ j)
    (f g : H → ℝ) :
    Real.log (partition ν (fun x => α * (f (X i x) + g (X j x)))) ≤
      α * (Real.log (partition ν (fun x => f (X i x))) +
        Real.log (partition ν (fun x => g (X j x)))) := by
  let F := fun x => α * (f (X i x) + g (X j x))
  let μ := tilt ν F
  have hs : sublaw μ ν := tilt_sublaw ν F
  have hi := tilt_lower (map_sublaw hs (X i)) f
  have hj := tilt_lower (map_sublaw hs (X j)) g
  simp only [partition,Law.avg_map] at hi hj
  have hh := (mul_le_mul_of_nonneg_left (add_le_add hi hj) ha).trans (h μ hs i j hij)
  have he : μ.KL ν =
      α * (μ.avg (fun x => f (X i x)) + μ.avg (fun x => g (X j x))) -
        Real.log (partition ν F) := by
    rw [show μ.KL ν = μ.avg F - Real.log (partition ν F) from tilt_identity ν F]
    unfold F
    rw [Law.avg_smul,Law.avg_add]
  rw [he] at hh
  change Real.log (partition ν F) ≤ _
  unfold partition at hh ⊢
  linarith only [hh]

#print axioms tilt_identity
#print axioms contract_exp
end Cyclic.Orders.Scalar
end
