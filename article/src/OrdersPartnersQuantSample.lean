import OrdersPartnersQuantChart
import OrdersPartnersQuantTests

noncomputable section
namespace Cyclic.Orders.Fibre
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers Gowers.Glue
variable {k p s m B : ℕ}

def sampleExponent (k : ℕ) := 3*k+3

lemma sample_bits (hB : 2 ≤ B) (hm : m ≤ B) :
    Nil.Sampling.bits k m B ≤ B^sampleExponent k := by
  have h₁ : m+1 ≤ 2*B := by omega
  unfold Nil.Sampling.bits
  calc
    _ ≤ (2*B)*k+B+B*k+B := by gcongr
    _ = B * (3*k+2) := by ring
    _ ≤ _ := stretch hB _

lemma sample_dim (hB : 2 ≤ B) (hm : m ≤ B) :
    B*(m+1)^k ≤ B^sampleExponent k := by
  have h₁ : m+1 ≤ B^2 := by nlinarith
  calc
    _ ≤ B*(B^2)^k := Nat.mul_le_mul_left B (Nat.pow_le_pow_left h₁ _)
    _ = B^(2*k+1) := by rw [pow_succ' B (2*k), pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold sampleExponent; omega)

variable [NeZero p]

omit [NeZero p] in
lemma Frame.affine_samples (a : Frame p s m) :
    ∃ (L : X p s →+ X p s) (h : Fin m → X p s),
      ∀ x v, Nil.affine (0+L x) h v = replace a v x := by
  let L : X p s →+ X p s := AddMonoidHom.mk' (fun x => Function.update x a.i 0)
    (by
      intro x y
      funext j
      by_cases hj : j = a.i
      · simp [hj]
      simp [hj])
  let h : Fin m → X p s := fun j => Pi.single a.i (a.seed j)
  refine ⟨L,h,?_⟩
  intro x v
  funext j
  rw [zero_add]
  change (Function.update x a.i 0 + ∑ l ∈ v, h l) j = _
  rw [Pi.add_apply,Finset.sum_apply]
  by_cases hj : j = a.i
  · simp [replace,h,hj,CyclicSampling.sample]
  simp [replace,h,hj]

theorem Distance.sample {ρ : DistFn p s} (h : Distance k B ρ) (hB : 2 ≤ B) (hm : m ≤ B)
    (a : Frame p s m) :
    ∃ σ : DistFn p s, Distance k (B^sampleExponent k) σ ∧
      ∀ x y v, ρ (replace a v x) (replace a v y) ≤ σ x y := by
  obtain ⟨d,hd,G,hk,hG,g,hg,R,h₁,h₂,he⟩ := h
  obtain ⟨L,v,hv⟩ := a.affine_samples
  obtain ⟨P,hP,hp⟩ := Nil.Sampling.sample_orbit hg 0 L v
  let U := Nil.Sampling.cubeModel G m
  have hb : Nil.Sampling.bits k m B ≤ B^sampleExponent k := sample_bits hB hm
  have hdim : Nil.Sampling.dim G m ≤ B^sampleExponent k :=
    (Nil.Sampling.dim_poly G m).trans (by
      rw [hk]
      exact (Nat.mul_le_mul_right _ hd).trans (sample_dim hB hm))
  have hchart : U.ChartBound ((2:ℝ)^(B^sampleExponent k)) :=
    (Nil.Sampling.chart_bound G m hG).mono (two_pow_real (by rw [hk]; exact hb))
  have hscale : (2:ℝ)^B * 2^m ≤ 2^(B^sampleExponent k) := by
    rw [← pow_add]
    exact two_pow_real (le_trans (by unfold Nil.Sampling.bits; omega) hb)
  refine ⟨fun x y => (2^B * 2^m) * U.dist (P x) (P y),
    ⟨_,hdim,U,hk,hchart,P,hP,_,one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)),hscale,fun _ _ => rfl⟩,?_⟩
  intro x y t
  dsimp only
  rw [he,← hv x t,← hv y t,← G.dist_congr (hp x t) (hp y t),mul_assoc]
  exact mul_le_mul h₂ (Nil.Sampling.decode_dist G m _ _ _) (G.dist_nonneg _ _) (by positivity)

#print axioms Distance.sample

end Cyclic.Orders.Fibre
end
