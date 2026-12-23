import OrdersCoordRealize

/-! A sign change in every ordered generator exchanges the two
commutator conventions on the same group and the same lattice. -/
noncomputable section
namespace Cyclic.Orders.Nil
open scoped ContDiff Manifold NNReal BigOperators commutatorElement
set_option autoImplicit false
variable {d : ℕ}

def paperComm {H : Type*} [Group H] (x y : H) := x⁻¹ * y⁻¹ * x * y

lemma integral_neg_iff (x : Vec d) : integral (-x) ↔ integral x := by
  have h (y : Vec d) (hy : integral y) : integral (-y) := by
    intro i
    obtain ⟨n,hn⟩ := hy i
    exact ⟨-n,by rw [Pi.neg_apply,hn,Int.cast_neg]⟩
  exact ⟨fun hx => by simpa only [neg_neg] using h _ hx, h x⟩

namespace Model
variable (G : Model d)

def paperBasis : Module.Basis (Fin d) ℝ G.Algebra := G.basis.map (LinearEquiv.neg ℝ)

def paperAxis (i : Fin d) : Multiplicative ℝ →* G.Point where
  toFun t := G.generator i t⁻¹
  map_one' := by simp
  map_mul' x y := by rw [mul_inv_rev, mul_comm, map_mul]

def paperChart : Vec d ≃ G.Point := (LinearEquiv.neg ℝ).toEquiv.trans G.ofVec

lemma paperChart_apply (x : Vec d) : G.paperChart x = G.ofVec (-x) := rfl
lemma paperCoord (x : G.Point) : G.paperChart.symm x = -G.ofVec.symm x := rfl
lemma paperAxis_eq (i : Fin d) (s : ℝ) :
    G.paperAxis i (Multiplicative.ofAdd s) = (G.generator i (Multiplicative.ofAdd s))⁻¹ :=
  map_inv (G.generator i) (Multiplicative.ofAdd s)

lemma paperAxis_deriv (i : Fin d) :
    HasDerivAt (fun t : ℝ => G.ofVec.symm (G.paperAxis i (Multiplicative.ofAdd t)))
      (show Vec d from G.paperBasis i) 0 := by
  have he : (fun t : ℝ => G.ofVec.symm (G.paperAxis i (Multiplicative.ofAdd t))) =
      -(fun t : ℝ => G.ofVec.symm (G.generator i (Multiplicative.ofAdd t))) := by
    change (fun t : ℝ => axis i (-t)) = -(fun t : ℝ => axis i t)
    ext t j
    by_cases h : j = i <;> simp [axis,h]
  rw [he]
  exact (G.generator_deriv i).neg

lemma paperChart_prod (x : Vec d) :
    (List.ofFn (fun i => G.paperAxis i (Multiplicative.ofAdd (x i)))).prod = G.paperChart x :=
  G.factors_prod (-x)

lemma paper_lattice (x : Vec d) : G.paperChart x ∈ G.lattice ↔ integral x :=
  integral_neg_iff x

lemma paper_adapted (x : Vec d) (n : ℕ) :
    G.paperChart x ∈ G.filtration n ↔ ∀ i, G.w i < n → x i = 0 := by
  change (∀ i, G.w i < n → (-x) i = 0) ↔ _
  simp only [Pi.neg_apply, neg_eq_zero]

lemma paper_structure (i j k : Fin d) :
    G.paperBasis.repr ⁅G.paperBasis i,G.paperBasis j⁆ k = -G.basis.repr ⁅G.basis i,G.basis j⁆ k := by
  change G.basis.repr (-⁅-G.basis i,-G.basis j⁆) k = _
  let _ : LieGroup 𝓘(ℝ,Vec d) (minSmoothness ℝ 3) G.Point :=
    LieGroup.of_le (show minSmoothness ℝ 3 ≤ ∞ by simp; exact WithTop.coe_le_coe.mpr le_top)
  have eq : ⁅-G.basis i, -G.basis j⁆ = ⁅G.basis i,G.basis j⁆ :=
    (neg_lie (G.basis i) (-G.basis j)).trans (by rw [lie_neg,neg_neg])
  rw [eq,map_neg,Finsupp.neg_apply]

lemma paper_comm (i j : Fin d) :
    G.paperChart.symm (paperComm (G.paperAxis i (Multiplicative.ofAdd 1))
      (G.paperAxis j (Multiplicative.ofAdd 1))) =
        -G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd 1),G.generator j (Multiplicative.ofAdd 1)⁆ := by
  rw [paperCoord,paperAxis_eq,paperAxis_eq,paperComm,_root_.inv_inv,_root_.inv_inv,commutatorElement_def]

lemma paper_height (M : ℕ) :
    G.PresentationHeight M ↔ ∀ i j k, ∃ n : ℤ,
      G.paperChart.symm (paperComm (G.paperAxis i (Multiplicative.ofAdd 1))
        (G.paperAxis j (Multiplicative.ofAdd 1))) k = n ∧ |(n:ℝ)| ≤ M := by
  rw [G.presentation_iff]
  simp only [G.paper_comm, Pi.neg_apply]
  constructor
  · intro h i j k
    obtain ⟨n,hn,hb⟩ := h i j k
    exact ⟨-n,by rw [hn,Int.cast_neg],by simpa using hb⟩
  · intro h i j k
    obtain ⟨n,hn,hb⟩ := h i j k
    exact ⟨-n,by rw [Int.cast_neg,← hn,neg_neg],by simpa using hb⟩

lemma paper_rationality (M : ℕ) :
    G.Rationality M ↔ ∀ i j k,
      RatHeight M (G.paperBasis.repr ⁅G.paperBasis i,G.paperBasis j⁆ k) := by
  have aux {x : ℝ} (h : RatHeight M x) : RatHeight M (-x) := by
    obtain ⟨q,rfl,hn,hd⟩ := h
    exact ⟨-q, by simp, by simpa using hn, by simpa using hd⟩
  rw [G.rationality_iff]
  simp only [G.paper_structure]
  exact ⟨fun h i j k => aux (h i j k),fun h i j k => by simpa using aux (h i j k)⟩

#print axioms paperChart_prod
#print axioms paperAxis_deriv
#print axioms paper_height
#print axioms paper_rationality
end Model
end Cyclic.Orders.Nil
end
