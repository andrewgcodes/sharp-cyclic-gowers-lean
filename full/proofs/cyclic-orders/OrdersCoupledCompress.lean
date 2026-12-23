import OrdersCoupledRank

/-! Expand the signed combinations in the original
list. A word of length k increases the co-ordinate bound and
the error bound by at most k. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
open Smoothed (patch Covers)
variable {j k M R D : ℕ} {v : Fin k → G}

section
lemma coeff_le {z : Z m} {N : ℕ} (h : ‖realZ z‖ ≤ N) (i : Fin m) :
    (z i).natAbs ≤ N := by
  have ht := (norm_le_pi_norm _ i).trans h
  change ‖(z i:ℝ)‖ ≤ _ at ht
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at ht
  exact Nat.cast_le.mp ht

lemma restore {x : G} {L : ℝ} {N : ℕ}
    (h : ∀ i, ∃ z : Z m, ‖realZ z‖ ≤ N ∧ Close π L (D • v i - read u z))
    (hx : Covers π H v x) :
    ∃ z : Z m, (∀ i, (z i).natAbs ≤ k*N) ∧ Close π (D*H+k*L) (D • x - read u z) := by
  choose z hz y hy he using h
  obtain ⟨w,hw,e,hb,he'⟩ := hx
  have h₀ : read v w = Denom.Exact.ev v w := read_apply ..
  rw [← h₀] at he'
  refine ⟨read z w,?_,D • e + read y w,?_,?_⟩
  · intro i
    simpa using NearFour.Anchor.read_bound (fun a => coeff_le (hz a)) hw i
  · apply (norm_add_le ..).trans
    refine add_le_add ((norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) ?_
    rw [read_apply]
    apply (norm_sum_le ..).trans
    have ht (i : Fin k) (_ : i ∈ univ) : ‖w i • y i‖ ≤ L := by
      apply (norm_zsmul_le ..).trans
      rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hw i)).trans (hy i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum ht
  rw [map_add,map_nsmul,he',smul_sub,read_apply y,map_sum,read_apply z,map_sum,read_apply v,smul_sum]
  simp only [map_zsmul,he,smul_sub,sum_sub_distrib,smul_comm D (w _)]
  abel

#print axioms restore
end

/-! Pass directly from a coefficient patch to a short
progression in the original group up to error. There are no
regularity or injectivity assumptions on the error map. -/
section
def width (k D K m r : ℕ) := k*(D*K + (m+r)*(3*K^4))

def cost (k D K m r : ℕ) := D + k*(D*2 + (m+r)*(3*K^3*2))

theorem compress (hK : K^5 ≤ M) (hp : 2 ≤ K) (hr : R+1 ≤ K^3) (hH : 0 ≤ H)
    (hd : M^k ≤ 2^(3*j)*(patch π H v M).card)
    (hR : 2^(3*j+3*k) ≤ K^R) :
    ∃ m ≤ R, ∃ (u : Fin m → G) (D : ℕ), 1 ≤ D ∧ D ≤ K^2 ∧
      (∀ i, u i ∈ sums K (seed v)) ∧ ∀ x, Covers π H v x →
      ∃ z : Z m, (∀ i, (z i).natAbs ≤ width k D K m r) ∧
        Close π (↑(cost k D K m r)*H) (D • x - read u z) := by
  obtain ⟨m,hm,u,hu,h⟩ := frame hK hp hr hd hR
  obtain ⟨D,hD,hD',hh⟩ := uniform (by exact Set.mem_insert _ _) (by omega) (add_nonneg hH hH) h
  refine ⟨m,hm,u,D,hD,hD',hu,?_⟩
  intro x hx
  have hi (i : Fin k) := hh (v i) (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  let N := D*K + (m+r)*(3*K^4)
  let L : ℝ := D*(H+H) + ((m:ℝ)+r)*(3*K^3*(H+H))
  have h' (i) : ∃ z : Z m, ‖realZ z‖ ≤ N ∧ Close π L (D • v i - read u z) := by
    obtain ⟨z,hz,he⟩ := hi i
    refine ⟨z,?_,he⟩
    simpa only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hz
  rw [show (cost k D K m r:ℝ)*H = D*H + k*L by unfold cost L;push_cast;ring]
  exact restore h' hx

#print axioms compress
end

end Cyclic.Orders.Joint.Coupled
end
