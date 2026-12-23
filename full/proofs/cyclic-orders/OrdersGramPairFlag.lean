import OrdersGramPairFlagBias
import OrdersFlagDefs
import OrdersWeylGrid

/-! Fix all but one derivative direction. The nonvanishing face
is a complex one-bounded function to which the guarded test applies. -/
noncomputable section
namespace Cyclic.Orders.Flag.Gram
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p r : ℕ}

def base (f : ZMod p → ℂ) (h : X p r) (i : Fin r) (x : ZMod p) : ℂ :=
  ∏ w ∈ (univ.erase i).powerset, twist (r-(w.card+1)) (f (vertex h x w))

lemma base_bdd {f : ZMod p → ℂ} (hf : Bdd f) (h : X p r) (i : Fin r) : Bdd (base f h i) := by
  intro x
  rw [base,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun w _ => ?_
  rw [norm_twist]
  exact hf _

lemma der_update (f : ZMod p → ℂ) (h : X p r) (i : Fin r) (a : ZMod p) :
    der f (Function.update h i a) = fun x => conj (base f h i x) * base f h i (x+a) := by
  funext x
  have he : (univ : Finset (Fin r)).powerset = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i)]
  unfold der corner base
  rw [← powerset_univ,he,prod_powerset_insert (notMem_erase i _),map_prod]
  congr 1
  · refine prod_congr rfl fun w hw => ?_
    have hi := notMem_of_erase_pow hw
    have hcard : w.card + 1 ≤ r := by
      have hh := card_le_univ (insert i w)
      rwa [card_insert_of_notMem hi,Fintype.card_fin] at hh
    rw [vertex_update _ _ _ hi,show r-w.card = r-(w.card+1)+1 by omega,twist_succ]
  · refine prod_congr rfl fun w hw => ?_
    have hi := notMem_of_erase_pow hw
    rw [vertex_insert _ _ hi,Function.update_self,vertex_update _ _ _ hi,card_insert_of_notMem hi]

theorem weyl {p m d r j n L : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {w : ZMod p → ℝ} {f : ZMod p → ℂ}
    {b : ZMod p → Vec m} {guard : ZMod p → ℂ}
    (h : X p r) (i : Fin r) (B : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ)
    (hj : 1 ≤ j) (hn : 8*j ≤ n)
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Bdd f)
    (hb : Stable ((2:ℝ)^j) b guard) (hc : ∀ a, Congruent γ a (b a))
    (hbias : eps j ≤ 𝔼 a, ‖guard a‖^2 * (𝔼 y, (w y:ℂ) *
      (autocorr (der f (Function.update h i a)) y * e (-B (Test.vec γ y) (b a)))).re) :
    ∃ c d : ZMod p → ℂ, (∀ t, ‖c t‖ ≤ 1) ∧ (∀ v, ‖d v‖ ≤ 1) ∧
      eps (8*j) ≤ ‖𝔼 t, 𝔼 v, (w t:ℂ) * (w v:ℂ) * c t * d v *
        e (B (Test.vec γ t) (Test.vec γ v) - B (Test.vec γ v) (Test.vec γ t))‖ := by
  simp only [der_update] at hbias
  exact single B hj hn hw (base_bdd hf h i) hb hc hbias

theorem approx {p m d r j n L : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {w : ZMod p → ℝ} {f : ZMod p → ℂ}
    {b : ZMod p → Vec m} {guard : ZMod p → ℂ}
    (h : X p r) (i : Fin r) (B : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ)
    (hj : 1 ≤ j) (hn : 8*j+5 ≤ n) (hL : 2 ≤ L)
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Bdd f)
    (hb : Stable ((2:ℝ)^j) b guard) (hc : ∀ a, Congruent γ a (b a))
    (hbias : eps j ≤ 𝔼 a, ‖guard a‖^2 * (𝔼 y, (w y:ℂ) *
      (autocorr (der f (Function.update h i a)) y * e (-B (Test.vec γ y) (b a)))).re)
    (z : ℕ) {t v : ZMod p} (ht : Bohr (Fin.append γ χ) (eps (L+(2*(8*j)+4)+z)) t)
    (hv : Bohr (Fin.append γ χ) (eps (L+(2*(8*j)+4))) v) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2^(2*(8*j)+4) ∧ ∃ a : ℤ,
      |(B (Test.vec γ t) (Test.vec γ v) - B (Test.vec γ v) (Test.vec γ t)) - a/(q:ℝ)| ≤ eps z := by
  obtain ⟨c,d',hs,hd,hk⟩ := weyl h i B hj (by omega) hw hf hb hc hbias
  exact WeylGrid.approx hw hn hL B c d' hs hd hk z ht hv

#check weyl
#print axioms weyl
#check approx
#print axioms approx
end Cyclic.Orders.Flag.Gram
end
