import OrdersSlideEncode

/-! Select labels whose columns are independent after
reduction modulo a prime in their actual image lattice. -/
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

variable {p r u : ℕ} [Fact (Nat.Prime p)]

def reduce (p : ℕ) : Z u →+ (Fin u → ZMod p) :=
  AddMonoidHom.mk' (fun c i => (c i : ZMod p))
    (fun x y => by funext i;simp only [Pi.add_apply,Int.cast_add])

omit [Fintype I] in
lemma reduction_spans (c : I → Z u) (hc : Submodule.span ℤ (Set.range c) = ⊤) :
    Submodule.span (ZMod p) (Set.range (reduce p ∘ c)) = ⊤ := by
  let V := Submodule.span (ZMod p) (Set.range (reduce p ∘ c))
  have h : ∀ x : Z u, reduce p x ∈ V := by
    intro x
    have hx : x ∈ Submodule.span ℤ (Set.range c) := by rw [hc];exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span (Set.mem_range_self i)
    | zero => rw [map_zero];exact V.zero_mem
    | add a b _ _ ha hb => rw [map_add];exact V.add_mem ha hb
    | smul n y _ hy =>
      rw [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod p)]
      exact V.smul_mem _ hy
  apply top_unique
  intro x _
  have he : reduce p (fun i => ((x i).val:ℤ)) = x := by
    funext i
    change (((x i).val:ℤ) : ZMod p) = x i
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← he]
  exact h _

omit [Fintype I] in
lemma independent (c : I → Z u) (hc : Submodule.span ℤ (Set.range c) = ⊤) (hr : r ≤ u) :
    ∃ b : Fin r → I, LinearIndependent (ZMod p) (fun i => reduce p (c (b i))) := by
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod p)
    (Set.range (reduce p ∘ c))
  have he : finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (reduce p ∘ c))) = u := by
    rw [reduction_spans c hc,finrank_top,finrank_pi,Fintype.card_fin]
  let e := Fin.castLEEmb (hr.trans_eq he.symm)
  choose b hb using fun i => hf (e i)
  refine ⟨b,?_⟩
  rw [show (fun i => reduce p (c (b i))) = f ∘ e from funext hb]
  exact hi.comp e e.injective

#print axioms independent
end Cyclic.Orders.Joint.Slide
end
