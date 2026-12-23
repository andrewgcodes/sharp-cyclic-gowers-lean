import OrdersCoefficientsNearFourFrame

/-! The corrected difference graph has only polynomially many
discrepancies per original pair class. The retained points are
indexed by a subtype to keep the horizontal injection intact. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module
open Sharp (eps)
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false

lemma add_radius {n a b c r : ℕ} (hn : 2 ≤ n) (hr : r ≤ a*n) :
    (2:ℝ)^(c*n)*((r:ℝ)+1)+2^(b*n) ≤ 2^((c+a+b+1)*n) := by
  have hs : (r:ℝ)+1 ≤ 2^(a*n) := by
    have h : r+1 ≤ 2^(a*n) := (Nat.succ_le_succ hr).trans Nat.lt_two_pow_self
    exact_mod_cast h
  apply (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^(c*n))) le_rfl).trans
  rw [← pow_add]
  have h1 : c*n+a*n ≤ (c+a+b)*n := by simp only [add_mul]; omega
  have h2 : b*n ≤ (c+a+b)*n := by simp only [add_mul]; omega
  apply (add_le_add (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h1)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h2)).trans
  rw [← mul_two,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by simp only [add_mul,one_mul]; omega)

theorem refine_graph (A c : ℕ) (ha : 1 ≤ A) (hc : 1 ≤ c) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {I G E α : Type} [Fintype I] [Nonempty I]
      [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [Fintype α] (π : E →+ G), Far π 1 →
    ∀ (X : I → ZMod p × G), Function.Injective (Prod.fst ∘ X) →
    ∀ (φ : I × I → α), (metric π p).precise X φ 1 →
    Fintype.card α ≤ 2^(A*n)*Fintype.card I → Fintype.card (ZMod p) ≤ 2^(A*n)*Fintype.card I →
    Patch (c*n) π X →
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (u : J → I) (g : J → G) (T : Finset G),
      Function.Injective u ∧ Fintype.card I ≤ 2^(B*n)*Fintype.card J ∧ T.card ≤ 2^(B*n) ∧
      (∀ i, Close π ((2:ℝ)^(B*n)) ((X (u i)).2 - g i)) ∧
      ∀ a b c' d, φ (u a,u b) = φ (u c',u d) → g a-g b-(g c'-g d) ∈ T := by
  obtain ⟨a,_,ha'⟩ := affine_basis (A+c) (by omega)
  obtain ⟨b,_,hb⟩ := round_graph c hc
  let B := c+a+b+1
  refine ⟨B,by unfold B; omega,?_⟩
  intro n hn p _ I G E α _ _ _ _ _ _ _ π hπ X hi φ hφ hα hp P
  obtain ⟨i₁,hi₁⟩ := Cube.pr_exists ((eps_pos _).trans_le P.mass)
  let : Nonempty (Subtype P.S) := ⟨⟨i₁,hi₁⟩⟩
  have hs := size_subtype P.mass
  let φ' := fun z : Subtype P.S × Subtype P.S => φ (z.1.val,z.2.val)
  have hj : Fintype.card α ≤ 2^((A+c)*n)*Fintype.card (Subtype P.S) := by
    rw [add_mul]
    exact sub_count hα hs
  have hh : Fintype.card (ZMod p) ≤ 2^((A+c)*n)*Fintype.card (Subtype P.S) := by
    rw [add_mul]
    exact sub_count hp hs
  obtain ⟨S,i₀,r,v,f,hS,hi₀,_,hr,hf,he,hadd⟩ := ha' n hn
    (fun i : Subtype P.S => (X i.val).1) (hi.comp Subtype.val_injective) P.obs φ' hj hh
    (P.obs_diff hφ)
  obtain ⟨g,T,hg,hT,ht⟩ := P.round hπ hφ S i₀ v f hf he hadd (hb n hn)
  let : Nonempty (Subtype S) := ⟨⟨i₀,hi₀⟩⟩
  refine ⟨Subtype S,inferInstance,inferInstance,fun i => i.val.val,fun i => g i.val,T,
    Subtype.val_injective.comp Subtype.val_injective,?_,hT.trans ?_,?_,?_⟩
  · exact (sub_count hs (size_subtype hS)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
        unfold B; simp only [add_mul]; omega)))
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold B; omega))
  · exact fun i => (hg i.val i.property).mono (add_radius hn hr)
  · exact fun i j k l => ht i.val j.val k.val l.val i.property j.property k.property l.property

#print axioms refine_graph
end Cyclic.Orders.NearFour.Metric
end
