import PartnersStripDerivative

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [Fintype G] {V : Type} [AddCommGroup V]
  {a b d k l m n p : ℕ} {f g : G → ℝ} {B U : G → G → ℝ}
  {F R : Finset (G → ℝ)} {D : Finset ℝ} {T : G → Finset ℝ}
  {P : Fin d → G → ℝ} {ω : G → G → Fin d → ℤ} {ψ : G → Fin d → ℚ}


open Short.Lift

def initial (n : ℕ) := 360400*n + n^700000 + n^5000000 + n*n^1500000
def weightBits (n : ℕ) := initial n + residualBits (initial n)

def WeightedRows (m : ℕ) (g : G → ℝ) :=
  ∃ d ≤ m, ∃ (P : Fin d → G → ℝ) (ω : G → G → Fin d → ℤ)
    (ψ : G → Fin d → ℚ) (U : G → G → ℝ) (C : G → Finset ℝ) (x₀ : G),
    (∀ i, LowDefect m (P i)) ∧ (∀ a b i, (ω a b i).natAbs ≤ 2^m) ∧
    (∀ a b i, defect ψ a b i = (ω a b i : ℚ)) ∧ (∀ a i, |ψ a i| ≤ (2:ℚ)^m) ∧
    (∀ a, LowDefect m (U a)) ∧ (∀ a, Few m (C a)) ∧
    goodPairs g U (fun a x => weighted P (ω a (x-x₀)) x) C

set_option exponentiation.threshold 5000001 in
theorem corrected (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : G, p • x = 0) (hf : Few n F) (hD : Few n D) (herr : errors F ⊆ D)
    (hparts : parts g F D) (hB : ∀ a, LowDefect n (B a)) (ht : ∀ a, Few n (T a))
    (hrow : ∀ a, rowEquation (Cube.deriv g a) (B a) F (T a)) (h : Matches n B F) :
    ∃ (W : G → G → ℝ) (F' : Finset (G → ℝ)) (D' : Finset ℝ),
      Few (360400*n) F' ∧ Few (360400*n) D' ∧ errors F' ⊆ D' ∧ parts g F' D' ∧
      (∀ x, W x ∈ F') ∧ WeightedRows (weightBits n) (fun x => g x - W x x) := by
  obtain ⟨U,hU,d,hd,P,ω,ψ,hP,hω,he,_,hψ,hψ',_,_⟩ := weighted_lifts hn hp hlarge
    (e := 1) (by simpa using hann) _ (image_stable n) B (covered_rows hf h) (-1)
  have hdef (f) (h : f ∈ F) : LowDefect n f :=
    hD.sub (fun _ e => herr (mem_biUnion.mpr ⟨f,h,e⟩))
  obtain ⟨R,V,hR,hR',hV,hrow'⟩ := correct_rows hf h hU hB hdef ht hrow
  have hU' := hU.1
  have h₀ : 360400*n ≤ initial n := by unfold initial; omega
  have h₁ : n^700000 ≤ initial n := by unfold initial; omega
  have h₂ : n^5000000 ≤ initial n := by unfold initial; omega
  have h₃ : n*n^1500000 ≤ initial n := by unfold initial; omega
  have hp' (i) : LowDefect (initial n) (P i) :=
    (LowDefect.differences hB (hP i)).mono ((by omega : (n+n)*9 ≤ 360400*n).trans h₀)
  have hu (a) : LowDefect (initial n) (U a) :=
    (LowDefect.differences hB (hU' a)).mono ((by omega : (n+n)*3 ≤ 360400*n).trans h₀)
  have hw (a b i) := (hω a b i).trans (Nat.pow_le_pow_right (by decide) h₂)
  obtain ⟨x₀,W,C,hW,hC,hg⟩ := variable_labels (hR.mono (by omega))
    (fun f e => (hR' f e).mono (by omega)) (hd.trans h₁) hp' hw
    (fun a => (hV a).mono (by omega)) hu
    (fun a b => Few.mono (n := n*n^1500000) (he a b) h₃) hrow'
  have h' : Few (360400*n) (F ∪ R) :=
    ((hf.mono (by omega)).union hR).mono (by omega)
  have h'' : Few (360400*n) (D ∪ errors R) :=
    ((hD.mono (by omega)).union (LowDefect.union hR hR')).mono (by omega)
  have hm : initial n ≤ weightBits n := Nat.le_add_right _ _
  refine ⟨W,F ∪ R,D ∪ errors R,h',h'',?_,?_,fun x => mem_union_right _ (hW x),
    d,(hd.trans h₁).trans hm,P,ω,ψ,U,C,x₀,fun i => (hp' i).mono hm,
    fun a b i => (hw a b i).trans (Nat.pow_le_pow_right (by decide) hm),hψ,
    fun a i => (hψ' a i).trans (pow_le_pow_right₀ (by norm_num) (h₂.trans hm)),
    fun a => (hu a).mono hm,fun a => (hC a).mono (Nat.le_add_left _ _),hg⟩
  · intro v hv
    obtain ⟨f,hf,hv⟩ := mem_biUnion.mp hv
    rcases mem_union.mp hf with h|h
    · exact mem_union_left _ (herr (mem_biUnion.mpr ⟨f,h,hv⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f,h,hv⟩)
  · intro x a b c
    have h := at_mono (subset_union_left (s₁ := F) (s₂ := R))
    exact add_subset_add (add_subset_add (add_subset_add
      (add_subset_add subset_union_left (h x)) (h a)) (h b)) (h c) (hparts x a b c)

#print axioms corrected

end Cyclic.Partners.Strip
end
