import DenomBox
import DenomReturnDefs
import NetworkDilationWeak

/-! A common integral box for all active rows on a finite p-group.
We can apply this result directly to the product of the base and steps. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G : Type} [AddCommGroup G] [Fintype G]
variable {z : G → Fin d → ℚ} {α : Fin d → ℝ}

def row (z : G → Fin d → ℚ) (α : Fin d → ℝ) (x : G) := fun i => z x i • α i

def Active (m : ℕ) (z : G → Fin d → ℚ) (α : Fin d → ℝ) (c : Fin d → ℤ) : Prop :=
  (∀ i, (c i).natAbs ≤ 2^m) ∧
    ∃ v, 1/(2:ℝ)^m ≤ pr (fun x => ev (row z α x) c = v)

omit [AddCommGroup G] [Fintype G] in
theorem read_row (z : G → Fin d → ℚ) (α : Fin d → ℝ) (c : Fin d → ℤ) (x : G) :
    Fintype.linearCombination ℚ (fun i => c i • α i) (z x) = ev (row z α x) c := by
  rw [Fintype.linearCombination_apply]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem one_active (hn : 2 ≤ n) (hd : d ≤ n) (hp : Nat.Prime p) (ht : 2^n < p)
    (hann : ∀ x : G, p^e • x = 0) (hz : ∀ x i, |z x i| ≤ (2:ℚ)^n)
    (hdef : ∀ x y i, ∃ a : ℤ, defect z x y i = (a:ℚ))
    {c : Fin d → ℤ} (h : Active n z α c) :
    ∃ W : Fin d → ℝ, ∀ x, IBox (n^22) W (ev (row z α x) c) := by
  obtain ⟨v,hv⟩ := h.2
  let A := univ.filter fun x => ev (row z α x) c = v
  have ha : Fintype.card G ≤ 2^n * A.card := by
    rw [popular,div_le_iff₀ (by positivity),mul_comm] at hv
    change (Fintype.card G:ℝ) ≤ 2^n * A.card at hv
    exact_mod_cast hv
  let D := Fintype.linearCombination ℚ (fun i => c i • α i)
  have hf : ∀ x ∈ A, D (z x) = v :=
    fun x hx => (read_row z α c x).trans (mem_filter.mp hx).2
  obtain ⟨W,hW⟩ := Network.Dilation.weakrows hn hd hp ht hann z D hz hdef ha hf
  refine ⟨W,fun x => ?_⟩
  rw [← read_row]
  exact hW x

def activeBits (n : ℕ) := n+(n^5+n^22)

theorem active_rows (hn : 2 ≤ n) (hd : d ≤ n) (hp : Nat.Prime p) (ht : 2^n < p)
    (hann : ∀ x : G, p^e • x = 0) (hz : ∀ x i, |z x i| ≤ (2:ℚ)^n)
    (hdef : ∀ x y i, ∃ a : ℤ, defect z x y i = (a:ℚ)) (α : Fin d → ℝ) :
    ∃ k ≤ n*n, ∃ W : Fin k → ℝ,
      ∀ c, Active n z α c → ∀ x, IBox (activeBits n) W (ev (row z α x) c) := by
  let S := {c | Active n z α c}
  obtain ⟨r,hr,g,D,hg,hD,_,h⟩ := Short.common_minor S hn hd (fun _ hc => hc.1)
  choose W hW using fun i => one_active hn hd hp ht hann hz hdef (hg i : Active n z α (g i))
  let P := Exact.flatten W
  let P' := fun j => (D:ℚ)⁻¹ • P j
  refine ⟨r*d,Nat.mul_le_mul (hr.trans hd) hd,P',?_⟩
  intro c hc x
  obtain ⟨a,ha,he⟩ := h c hc.1 (Submodule.subset_span
    (Set.mem_image_of_mem (fun u i => (u i : ℚ)) (show c ∈ S from hc)))
  have hw (i) : Network.Word (2^(n^22)) P (Network.ev (row z α x) (g i)) :=
    IBox.flatten (P := W) i (hW i x)
  have hu := Network.Word.combo a ha _ hw (hr.trans hd)
  rw [← Network.reconstruct (row z α x) a g c he] at hu
  obtain ⟨u,hb,hE⟩ := hu
  have hsize : n*(2^(n^5)*2^(n^22)) ≤ 2^(activeBits n) := by
    rw [activeBits,pow_add 2 n,pow_add 2 (n^5)]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  refine ⟨u,fun i => (hb i).trans hsize,?_⟩
  have he' : (D:ℚ) • ev (row z α x) c = ev P u := by rw [Nat.cast_smul_eq_nsmul]; exact hE
  have hd' : (D:ℚ) ≠ 0 := by positivity
  calc
    _ = (D:ℚ)⁻¹ • ev P u := by rw [← he', inv_smul_smul₀ hd']
    _ = _ := by
      rw [ev,smul_sum]
      exact sum_congr rfl fun _ _ => smul_comm _ _ _

#print axioms one_active
#print axioms active_rows

end Cyclic.Denom.Return
end
