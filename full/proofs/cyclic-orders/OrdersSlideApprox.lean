import OrdersSlideSmall

/-! For every natural multiple choose a correction on all
labels at once. There is no cost depending on that multiple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

def Correction (A : I → Z m) (s : ℕ) (F e : I → ℝ) :=
  (∀ i, |e i| ≤ eps s) ∧ ∃ L : Z m →+ ℝ, ∀ i, quotient (F i - e i) = quotient (L (A i))

theorem multiple (h : Test.Sparse A z q J) (ho : A o = 0) (hk : J+2 ≤ 2^k)
    (hq : horizon k s ≤ q) (hf : F o = 0)
    (hz : ∀ w, Tests A q w → eval F w = 0) (n : ℕ) :
    ∃ e, Correction A s (n • F) e := by
  have he : Test.Flat (2^horizon k s) A (n • F) := by
    intro w hw ha
    have hu := hz w ⟨hw.trans (Nat.pow_le_pow_right (by decide) hq),ha⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ,eval_scaled,hu]
    norm_num
  have hh : (n • F) o = 0 := by simp [hf]
  obtain ⟨L,hL⟩ := Test.approximate o ho (h.restrict hq) hk (n • F) hh he
  let g := fun i => (n • F) i - L (A i)
  refine ⟨fun i => g i - (round (g i):ℝ),hL,L,?_⟩
  intro i
  rw [show (n • F) i - (g i - round (g i)) = L (A i) + round (g i) by unfold g;ring,
    map_add,NearFour.Metric.quot_int,add_zero]

omit [Fintype I] in
lemma step {u v : I → ℝ} (hf : ∀ i, |F i| ≤ eps s)
    (hu : Correction A s (n • F) u) (hv : Correction A s ((n+1) • F) v) :
    F + u - v ∈ space A s := by
  obtain ⟨hu,M,hm⟩ := hu
  obtain ⟨hv,L,hl⟩ := hv
  refine difference F u v L M hf hu hv (fun i => ?_)
  rw [← hl,← hm,← map_sub,add_smul,one_smul,Pi.add_apply]
  congr 1
  abel

#print axioms multiple
#print axioms step
end Cyclic.Orders.Joint.Slide
end
