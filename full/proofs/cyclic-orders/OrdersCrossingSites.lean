import OrdersCrossingCombineChange

/-! Only the numerical sites of the two progressions
matter for the score. At each filter site the old test
is read at a pair of second arguments differing by v. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
variable {A' : I → ZMod p → ZMod p → ℂ} {c' : ZMod p → I → ℂ}
variable {t t' : ZMod p} {d : Draw p}


def sampleSite (d : Draw p) (l : Fin N) (a : Fin T) : ZMod p :=
  site d.2.2.2.2.2 l + a.val * d.2.2.2.1

lemma filter_change [NeZero T] {u v : ZMod p → ℂ} {r n x : ZMod p}
    (he : ∀ a : Fin T, ‖u (x+a.val*r) - v (x+a.val*r)‖ ≤ ε) :
    ‖isolate u T r n x - isolate v T r n x‖ ≤ ε := by
  rw [isolate,isolate,← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro a _
  rw [← sub_mul,norm_mul,Complex.norm_conj,norm_chi,mul_one]
  exact he a

omit [Fact (Nat.Prime p)] [Fintype I] in
lemma scores_change [NeZero N] {U W : I → ZMod p → ℂ} {u v : ZMod p → ℂ} {s : Seed p}
    (hw : ∀ i, Bdd (W i)) (hu : Bdd u) (i : I)
    (hd : ∀ l : Fin N, ‖U i (site s l) - W i (site s l)‖ ≤ δ)
    (he : ∀ l : Fin N, ‖u (site s l) - v (site s l)‖ ≤ ε) :
    ‖scores U u N s i - scores W v N s i‖ ≤ δ + ε := by
  unfold scores probe
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro l _
  exact paired_change (hu _) (hw i _) (hd l) (he l)

lemma shifted_change {g g' : ZMod p → ZMod p → ℂ} (hg : ∀ x, Bdd (g x))
    (hg' : ∀ x, Bdd (g' x)) {s v x : ZMod p}
    (h₁ : ‖g (t+s) x - g' (t'+s) x‖ ≤ ε) (h₂ : ‖g s (x+v) - g' s (x+v)‖ ≤ ε) :
    ‖shifted g t s v x - shifted g' t' s v x‖ ≤ ε + ε :=
  paired_change (hg _ _) (hg' _ _) h₁ h₂

#print axioms filter_change
#print axioms scores_change
#print axioms shifted_change

end Cyclic.Orders.Joint.Crossing
end
