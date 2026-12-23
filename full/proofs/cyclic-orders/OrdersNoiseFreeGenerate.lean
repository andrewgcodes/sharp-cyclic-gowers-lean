import OrdersNoiseFreeLimit

/-! Use the full coefficient alphabet on the very same
spanning list. Its near-relations occupy a definite fraction
of the box determined by the information budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}
variable {X : α → G} {S : α → Prop}

section
open NearFour.Exact.Fresh (Raw intVec intVec_surj)

def patch (π : Vec r →+ G) (H : ℝ) (v : Fin k → G) (M : ℕ) :=
  (univ.image (intVec (d:=k) (R:=M))).filter fun w => Close π H (ev v w)

lemma mem_patch {v : Fin k → G} {w : Fin k → ℤ} :
    w ∈ patch π H v M ↔ (∀ i, (w i).natAbs ≤ M) ∧ Close π H (ev v w) := by
  rw [patch,mem_filter]
  refine and_congr_left' ⟨?_,?_⟩
  · rintro hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact NearFour.Exact.Fresh.intVec_bound a
  intro hw
  obtain ⟨a,rfl⟩ := intVec_surj w hw
  exact mem_image_of_mem _ (mem_univ _)

lemma patch_zero {v : Fin k → G} (hh : 0 ≤ H) : 0 ∈ patch π H v M :=
  mem_patch.mpr ⟨by simp,0,by simpa using hh,by simp [ev]⟩

lemma large {j : ℕ} (h : relations π B M H j X S) (hh : 0 ≤ H)
    {v : Fin k → α} (hv : ∀ i, S (v i)) (hk : k ≤ B) (hb : k ≤ 2*j) (hm : 1 ≤ M) :
    M^k ≤ 2^(3*j)*(patch π H (X ∘ v) M).card := by
  let D := patch π H (X ∘ v) M
  have h₀ : 0 ∈ D := patch_zero hh
  have hd : 0 < D.card := card_pos.mpr ⟨_,h₀⟩
  by_cases hk' : 1 ≤ k
  · have ht := h k hk' hk M hm le_rfl v hv D h₀
      (fun w hw he => mem_patch.mpr ⟨fun i => (hw i).le,he⟩)
    change M^k ≤ 2^(3*j)*D.card
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow,Real.log_pow]
    have hlo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk'' : (k:ℝ) ≤ 2*j := by exact_mod_cast hb
    push_cast
    linarith only [hk'',ht,(Nat.cast_nonneg j : (0:ℝ) ≤ j),mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg j)]
  have hk₀ : M^k = 1 := by rw [show k = 0 by omega,pow_zero]
  rw [hk₀]
  change 0 < 2^(3*j)*D.card
  positivity

#print axioms mem_patch
#print axioms large
end

/-! The spanning list consists of tested values themselves,
all drawn from the same accepted set. Its large box retains
the near-relation count used for rank reduction. -/
section
theorem generate {j : ℕ} (h : relations π B M H j X S) (hh : 0 ≤ H)
    (hm : 2 ≤ M) (hb : 2*j < B) :
    ∃ (k : ℕ) (v : Fin k → α), k ≤ 2*j ∧ (∀ i, S (v i)) ∧
      Free π H (X ∘ v) ∧ (∀ u, S u → Covers π H (X ∘ v) (X u)) ∧
      M^k ≤ 2^(3*j)*(patch π H (X ∘ v) M).card := by
  rcases build π H X S (2*j+1) with ⟨k,v,hk,hv,hf,hc⟩ | ⟨v,hv,hf⟩
  · exact ⟨k,v,by omega,hv,hf,hc,large h hh hv (by omega) (by omega) (by omega)⟩
  have ht := free_limit h hm hv hf (by omega) hb
  have he : 2*j+1 ≤ 2*j := by exact_mod_cast ht
  omega

#print axioms generate
end

end Cyclic.Orders.Joint.Smoothed
end
