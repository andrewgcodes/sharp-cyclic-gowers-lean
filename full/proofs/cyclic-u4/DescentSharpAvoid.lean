import DescentSharpGrid
import DenomExactBox
import Mathlib.Algebra.Module.Submodule.Union

/-! Encode the tensor by one integer. For a fixed bit bound, there
are finitely many dense subsets and coefficient tables. Each table
of rank below n² permits only a proper subspace of rational encodings.
Avoid them simultaneously, then clear the common denominator. -/
noncomputable section
namespace Cyclic.DescentSharp
open Counting Finset Denom.Exact
open scoped Classical
set_option autoImplicit false

variable {n b d B : ℕ}

abbrev Coeff (B : ℕ) := ↥(Finset.Icc (-((2^B : ℕ) : ℤ)) ((2^B : ℕ) : ℤ))

def coeffOf {z : ℤ} (h : z.natAbs ≤ 2^B) : Coeff B :=
  ⟨z,mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast h))⟩

def table {X : Type} (z : X → Fin d → Coeff B) : (Fin d → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun P := fun x => ∑ i, P i * ((z x i).val : ℚ)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r u := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

abbrev Pattern (n b B : ℕ) :=
  Σ E : {E : Set (Grid n b) // Dense E}, Σ d : Fin (n^2), (E.val → Fin d.val → Coeff B)

def bad (p : Pattern n b B) : Submodule ℚ (Index n → ℚ) :=
  (table p.2.2).range.comap (eval p.1.val)

theorem bad_proper (p : Pattern n b B) : bad p ≠ ⊤ := by
  rcases p with ⟨⟨E,hE⟩,d,z⟩
  change (table z).range.comap (eval E) ≠ ⊤
  intro h
  have hm (c : Index n → ℚ) : eval E c ∈ (table z).range := by
    rw [← Submodule.mem_comap,h]
    exact Submodule.mem_top
  let f := (eval E).codRestrict (table z).range hm
  have hi : Function.Injective f := by
    intro x y he
    exact eval_injective hE (congrArg Subtype.val he)
  have hle := (LinearMap.finrank_le_finrank_of_injective hi).trans (table z).finrank_range_le
  simp only [Module.finrank_pi,Fintype.card_fin,Index,Fintype.card_prod] at hle
  exact d.isLt.not_ge (by simpa only [sq] using hle)

def rational {I : Type} (z : I → ℤ) : I → ℚ := fun i => (z i : ℚ)

lemma integral_multiple {I : Type} [Fintype I] (c : I → ℚ) :
    ∃ (k : ℚ) (z : I → ℤ), k ≠ 0 ∧ rational z = k • c := by
  let k := ∏ i, (c i).den
  have hk : 0 < k := prod_pos (fun i _ => Rat.den_pos _)
  refine ⟨k,fun i => ((k / (c i).den : ℕ) : ℤ) * (c i).num,by positivity,?_⟩
  funext i
  have hd : (c i).den ∣ k := dvd_prod_of_mem (fun j => (c j).den) (mem_univ i)
  rw [rational,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
    ← Rat.den_mul_eq_num,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hd]

theorem avoid (n b B : ℕ) :
    ∃ w : Index n → ℤ, ∀ p : Pattern n b B, rational w ∉ bad p := by
  obtain ⟨c,hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (bad (n := n) (b := b) (B := B)) bad_proper
  obtain ⟨k,w,hk,he⟩ := integral_multiple c
  exact ⟨w,fun p => by rw [he,(bad p).smul_mem_iff hk]; exact hc p⟩

def label (w : Index n → ℤ) (x : Grid n b) : ℤ :=
  ∑ a, w a * ((x.1 a.1).val : ℤ) * (x.2 a.2).val

lemma cast_label (w : Index n → ℤ) (x : Grid n b) :
    (label w x : ℚ) = bilinear (rational w) x := by
  simp only [label,bilinear,rational,term,digit,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,mul_assoc]

theorem grid_rank (n b B : ℕ) :
    ∃ w : Index n → ℤ, ∀ (E : Set (Grid n b)), Dense E →
      ∀ (d : ℕ) (P : Fin d → ℚ), (∀ x ∈ E, IBox B P (label w x : ℚ)) → n^2 ≤ d := by
  obtain ⟨w,hw⟩ := avoid n b B
  refine ⟨w,?_⟩
  intro E hE d P hP
  by_contra! hd
  choose z hz he using fun x : E => hP x.val x.property
  let c : E → Fin d → Coeff B := fun x i => coeffOf (hz x i)
  apply hw ⟨⟨E,hE⟩,⟨d,hd⟩,c⟩
  change eval E (rational w) ∈ (table c).range
  refine ⟨P,?_⟩
  funext x
  change (∑ i, P i * ((z x i : ℤ) : ℚ)) = bilinear (rational w) x.val
  rw [← cast_label,he]
  unfold ev
  apply sum_congr rfl
  intro i _
  rw [zsmul_eq_mul,mul_comm]

#print axioms bad_proper
#print axioms avoid
#print axioms grid_rank

end Cyclic.DescentSharp
