import U3ShortWidths
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# §3. Uniform coordinate widths

Induct on the finite set of active ambient coordinates. Each step builds
an integral basis, pays a factor bounded by an exponential in the current
rank, and accounts for the remaining factor by counting lattice points.
There is no dependence on the ambient dimension or on the dilation m.
-/

noncomputable section
namespace Cyclic.U3.Short
open Module Finset
set_option autoImplicit false

variable {ι : Type} {Λ : Submodule ℤ (ι → ℤ)} {R : ℝ}

def Supported (s : Finset ι) (Λ : Submodule ℤ (ι → ℤ)) : Prop :=
  ∀ x : Λ, ∀ i, x.val i ≠ 0 → i ∈ s

namespace Pivot
variable (p : Pivot Λ) {s : Finset ι}

theorem active (hs : Supported s Λ) : p.e ∈ s :=
  hs p.v _ (by rw [p.entry]; exact Nat.cast_ne_zero.mpr p.pos.ne')

theorem supported [DecidableEq ι] (hs : Supported s Λ) :
    Supported (s.erase p.e) p.image := by
  intro y i h
  obtain ⟨x,rfl⟩ := p.project_onto y
  rw [p.project_apply] at h
  apply mem_erase.mpr
  constructor
  · rintro rfl
    rw [p.entry,mul_comm,sub_self] at h
    contradiction
  · by_contra hi
    have h₁ : x.val i = 0 := by_contra fun h => hi (hs x i h)
    have h₂ : p.v.val i = 0 := by_contra fun h => hi (hs p.v i h)
    exact h (by rw [h₁,h₂,mul_zero,mul_zero,sub_self])

end Pivot

theorem estimate [Fintype ι] (s : Finset ι) (hs : Supported s Λ) (hR : 0 < R) :
    ∃ (r : ℕ) (b : Basis (Fin r) ℤ Λ) (W : Fin r → ℕ), Estimate R b W := by
  classical
  induction s using Finset.strongInductionOn generalizing Λ R with
  | _ s ih =>
    by_cases h : ∃ x : Λ, x ≠ 0
    · obtain ⟨p⟩ := shortest h
      obtain ⟨r,b,W,hb⟩ := ih _ (erase_ssubset (p.active hs)) (p.supported hs) (p.radius_pos hR)
      exact ⟨r+1,p.basis b,p.widths R W,p.step b hb hR⟩
    · push Not at h
      have : Subsingleton Λ := ⟨fun x y => (h x).trans (h y).symm⟩
      refine ⟨0,Basis.empty Λ,fun _ => 1,?_,?_,?_,?_⟩
      · exact fun i => i.elim0
      · simpa using (show 1 ≤ (box Λ R).ncard from box_pos Λ hR.le)
      · exact fun _ _ _ _ i => i.elim0
      · intro l _ _ T ht x _
        simpa [mass] using ht

/-- Positive widths for an integral basis. A single basis and a single
set of widths work for every positive integral dilation, including at
arbitrary real radii and in rank zero. -/
theorem widths : Widths := by
  intro ι _ Λ R hR
  obtain ⟨r,b,W,h⟩ := estimate univ (Λ := Λ) (fun _ _ _ => mem_univ _) hR
  have hr : finrank ℤ Λ = r := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  subst r
  exact ⟨b,W,h.positive,h.product,h.coord⟩

#print axioms estimate
#print axioms widths
end Cyclic.U3.Short
end
