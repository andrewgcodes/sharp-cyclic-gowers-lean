import OrdersRadixSeam

/-! For each real input at most one of the equally spaced
cuts loses its margin. Averaging the pointwise indicator inequality
does not require the input distribution to be uniform. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {m n U : ℕ} {Ω I : Type} [Fintype Ω] [Fintype I]


lemma seam_unique (i j : Fin m) (u : ℝ)
    (hi : ¬ClearAt (seam i) u (clearance m))
    (hj : ¬ClearAt (seam j) u (clearance m)) : i = j := by
  obtain ⟨a,ha⟩ := seam_witness i u hi
  obtain ⟨b,hb⟩ := seam_witness j u hj
  have he : (i.val:ℤ) + (m:ℤ)*a = (j.val:ℤ) + (m:ℤ)*b := by
    have ht : |(↑((i.val:ℤ)+(m:ℤ)*a):ℝ) - (↑((j.val:ℤ)+(m:ℤ)*b):ℝ)| < 1 := by
      rw [abs_lt] at ha hb ⊢
      constructor <;> linarith
    have hs : |((i.val:ℤ)+(m:ℤ)*a) - ((j.val:ℤ)+(m:ℤ)*b)| < (1:ℤ) := by
      exact_mod_cast ht
    rw [abs_lt] at hs
    omega
  have hh := congrArg (fun z : ℤ => (z:ZMod m)) he
  have hm : NeZero m := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  let _ : NeZero m := hm
  have hcast : (i.val:ZMod m) = (j.val:ZMod m) := by simpa using hh
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using
    congrArg ZMod.val hcast

lemma seam_sum (m : ℕ) (u : ℝ) :
    (∑ i : Fin m, if ¬ClearAt (seam i) u (clearance m) then (1:ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ i : Fin m, ¬ClearAt (seam i) u (clearance m)
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · exact (if_pos hi).le
    · intro j _ hj
      exact if_neg (fun he => hj (seam_unique j i u he hi))
    simp
  push Not at h
  simp [h]

theorem seam_probability (μ : Law Ω) (m : ℕ) (f : Ω → ℝ) :
    (∑ i : Fin m, μ.probability (fun x => ¬ClearAt (seam i) (f x) (clearance m))) ≤ 1 := by
  simp only [Law.probability,← Law.avg_sum]
  refine μ.avg_of_le fun x _ => le_trans (le_of_eq ?_) (seam_sum m (f x))
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : ClearAt (seam i) (f x) (clearance m) <;> simp [hi]

#print axioms seam_unique
#print axioms seam_sum
#print axioms seam_probability

end Cyclic.Orders.Joint.Radix
end
