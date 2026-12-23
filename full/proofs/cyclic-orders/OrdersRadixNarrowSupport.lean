import OrdersRadixNarrowCells

/-! Translate the support into the centered window with
a loss of six bits. The same estimate works for observations
with an arbitrary distribution on the original sites. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}


def portion (D : Low p → Prop) (t z : Low p) := D (z+t) ∧ Narrow z

variable [NeZero p]

theorem retain_narrow {D : Low p → Prop} (hd : eps n ≤ pr D) :
    ∃ t, eps (n+6) ≤ pr (portion D t) := by
  obtain ⟨v,hv⟩ := Return.pigeon D cellName hd
  obtain ⟨t,_,ht⟩ := Cube.pr_exists ((Sharp.Select.eps_pos _).trans_le hv)
  refine ⟨t,?_⟩
  rw [← Cube.pr_equiv (Equiv.addRight (-t)) (portion D t)]
  apply hv.trans
  apply Cube.pr_mono
  intro x hx
  change D (x + -t + t) ∧ Narrow (x + -t)
  rw [← sub_eq_add_neg,sub_add_cancel]
  exact ⟨hx.1,narrow_of_name (hx.2.trans ht.symm)⟩

lemma narrow_density : (1:ℝ)/64 ≤ pr (Narrow (p:=p)) := by
  obtain ⟨t,ht⟩ := retain_narrow (D:=fun _ : Low p => True) (n:=0)
    (by simp [Gowers.pr_expect,eps])
  have he : portion (fun _ : Low p => True) t = Narrow := by
    funext z
    exact true_and (Narrow z)
  rwa [he,show eps (0+6) = 1/64 by norm_num [eps]] at ht

theorem narrow_law {X : Type} [Fintype X] (μ : Law X) (b : X → Low p) :
    ∃ t, (1:ℝ)/64 ≤ μ.probability (fun x => Narrow (b x+t)) := by
  have hg (x : X) (_ : 0 < μ.mass x) :
      1-63/64 ≤ 𝔼 t : Low p, if Narrow (b x+t) then (1:ℝ) else 0 := by
    rw [← Gowers.pr_expect (fun t : Low p => Narrow (b x+t)),show (1:ℝ)-63/64 = 1/64 by norm_num]
    exact (narrow_density (p:=p)).trans_eq (Cube.pr_equiv (Equiv.addLeft (b x)) Narrow).symm
  simpa only [show (1:ℝ)-63/64 = 1/64 by norm_num] using
    freeze_law (δ:=63/64) μ (fun x t => Narrow (b x+t)) hg

#print axioms retain_narrow
#print axioms narrow_density
#print axioms narrow_law

end Cyclic.Orders.Joint.Radix
end
