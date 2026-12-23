import OrdersFlagDefs
import OrdersDenomFlagOffsets

/-! Restrict the already measured edge set to one cell of the joint
offsets. No factor of the analytic test is part of the coloring. -/
noncomputable section
namespace Cyclic.Orders.Flag.Polar
open NearFour (Vec Regular)
open NearFour.Exact (edge)
open Gowers Finset
open Sharp (eps)
open Cube (pr values)
open scoped Classical
set_option autoImplicit false
variable {p r m n : ℕ} [Fact (Nat.Prime p)] {Z : ZMod p → Vec m}

lemma freeze_array {I Ω V : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]
    {D : Ω → Prop} (hD : eps n ≤ pr D) {k : ℕ} (f : I → Ω → V)
    (hf : ∀ i, (values (f i)).card ≤ 2^k) :
    ∃ S : Ω → Prop, (∀ x, S x → D x) ∧ eps (n+k*Fintype.card I) ≤ pr S ∧
    ∃ x₀, ∀ x, S x → ∀ i, f i x = f i x₀ := by
  have h (i : I) : ∃ v : Ω → Fin (2^k), ∀ x y, v x = v y → f i x = f i y := by
    have hc : Fintype.card ↥(values (f i)) ≤ Fintype.card (Fin (2^k)) := by
      rw [Fintype.card_coe,Fintype.card_fin]; exact hf i
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨fun x => e ⟨_,Cube.value_mem (f i) x⟩,
      fun _ _ he => congrArg Subtype.val (e.injective he)⟩
  choose v hv using h
  let e : (I → Fin (2^k)) ≃ Fin (2^(k*Fintype.card I)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,pow_mul])
  obtain ⟨c,hc⟩ := Ordered.freeze_tag (j := k*Fintype.card I) (fun x => e (fun i => v i x)) hD
  obtain ⟨x₀,h₀,_⟩ := Cube.pr_exists ((eps_pos _).trans_le hc)
  exact ⟨_,fun _ h => h.2,hc,x₀,fun x hx i =>
    hv i x x₀ (congrFun (e.injective (hx.1.trans h₀.symm)) i)⟩

def scalar (r : ℕ) := -((r.factorial:ℝ)⁻¹)

theorem freeze (hp : r < p) (hz : Regular n Z) (s a : X p r)
    (b : Fin (copiesDiag r) → ZMod p) {D : X p r → Prop} (hD : eps n ≤ pr D) :
    ∃ S : X p r → Prop, (∀ h, S h → D h) ∧ eps (phaseCost r*n) ≤ pr S ∧
    ∃ C : Fin (copiesDiag r) → Fin r → Vec m, ∀ h, S h → ∀ j i,
      edge Z (s i) (a i + vertex (fun l => commonSlope r * h l) (b j) univ) =
        C j i + ∑ l, scalar r • Z (h l) := by
  let f := fun (ji : Fin (copiesDiag r) × Fin r) =>
    offset (r := r) Z (s ji.2) (a ji.2) (b ji.1) (commonSlope r)
  obtain ⟨S,hS,hρ,h₀,he⟩ := freeze_array hD f
    (fun _ => offset_card hp hz _ _ _)
  have hn : phaseCost r*n = n + (r.factorial+r)*n*Fintype.card (Fin (copiesDiag r) × Fin r) := by
    rw [phaseCost,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; ring
  refine ⟨S,hS,by rwa [hn],fun j i => (r.factorial:ℝ)⁻¹ • f (j,i) h₀ - Z (s i),?_⟩
  intro h hh j i
  dsimp only
  rw [← he h hh (j,i)]
  change Z (point (s i) (a i) (b j) (commonSlope r) h) - Z (s i) =
    (r.factorial:ℝ)⁻¹ • offset Z (s i) (a i) (b j) (commonSlope r) h - Z (s i) + _
  have hr : (r.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [offset,← Nat.cast_smul_eq_nsmul ℝ,smul_add,inv_smul_smul₀ hr,← smul_sum,scalar,neg_smul]
  abel

#print axioms freeze
end Cyclic.Orders.Flag.Polar
end
