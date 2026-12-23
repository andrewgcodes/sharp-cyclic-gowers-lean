import PartnersStripWeighted
import PartnersStripCarry
import ShortLift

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


def horiz (ψ : G → Fin d → ℚ) (t : G) (i : Fin d) (x : G) :=
  ψ (-t) i - ψ (x-t) i

omit [Fintype G] in
lemma horiz_eq (hψ : ∀ a b i, defect ψ a b i = (ω a b i : ℚ)) (t : G) (i : Fin d)
    (a x : G) :
    ψ a i + horiz ψ t i (x+a) - horiz ψ t i x = (ω a (x-t) i : ℚ) := by
  rw [← hψ,defect,Pi.sub_apply,Pi.add_apply,horiz,horiz,show a+(x-t)=x+a-t by abel]
  abel

omit [Fintype G] in
lemma horiz_int (hψ : ∀ a b i, defect ψ a b i = (ω a b i : ℚ)) (t : G) (i : Fin d)
    (a : G) : Whole (ψ a i + horiz ψ t i a) := by
  simpa only [zero_add,zero_sub,show horiz ψ t i 0 = 0 by simp [horiz],sub_zero]
    using (show Whole (ψ a i + horiz ψ t i (0+a) - horiz ψ t i 0) from
      ⟨_,horiz_eq hψ t i a 0⟩)

omit [Fintype G] in
lemma horiz_char (hψ : ∀ a b i, defect ψ a b i = (ω a b i : ℚ))
    (hb : ∀ a i, |ψ a i| ≤ (2:ℚ)^m) (t : G) (i : Fin d) :
    Char (m+1) (horiz ψ t i) := by
  refine ⟨by simp [horiz],fun x => ?_,?_⟩
  · rw [horiz,pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))
  · intro x y
    have h : Whole (ψ y i + horiz ψ t i (x+y) - horiz ψ t i x) := ⟨_,horiz_eq hψ t i y x⟩
    change Whole _
    convert (horiz_int hψ t i y).sub h using 1
    unfold defect
    abel

omit [Fintype G] in
lemma Char.mono {X : G → ℚ} (h : Char m X) (hm : m ≤ n) : Char n X :=
  ⟨h.1,fun x => (h.2.1 x).trans (pow_le_pow_right₀ (by norm_num) hm),h.2.2⟩

def productRows (X Y ell : Fin d → G → ℚ) (α : Fin d → ℝ) (a x : G) :=
  ∑ i, ((ell i a + X i (x+a) - X i x) * Y i x) • α i

def Products (m : ℕ) (g : G → ℝ) : Prop :=
  ∃ d ≤ m, ∃ (X Y ell : Fin d → G → ℚ) (α : Fin d → ℝ) (U : G → G → ℝ) (C : G → Finset ℝ),
    (∀ i, Char m (X i)) ∧ (∀ i, Char m (Y i)) ∧
    (∀ i a, Whole (ell i a + X i a)) ∧ (∀ i a, |ell i a| ≤ (2:ℚ)^m) ∧
    (∀ a, LowDefect m (U a)) ∧ (∀ a, Few m (C a)) ∧ goodPairs g U (productRows X Y ell α) C

omit [AddCommGroup G] in
lemma tag_sum {t : Fin d → G → ℝ} (ht : ∀ i, Few n (values (t i))) (d' : d ≤ m) :
    ∃ S : Finset ℝ, Few ((m+2)*m+n*m) S ∧
      ∀ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^m) → ∀ x, weighted t z x ∈ S := by
  let R := Fintype.piFinset (fun i => values (t i))
  let S := (coeff d m ×ˢ R).image (fun p => ∑ i, p.1 i • p.2 i)
  refine ⟨S,(((coeff_size d m).pair (Few.pi ht)).image _).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ d') (Nat.mul_le_mul_left _ d')),?_⟩
  intro z hz x
  refine mem_image.mpr ⟨(z,fun i => t i x),mem_product.mpr ⟨coeff_mem hz,
    Fintype.mem_piFinset.mpr (fun i => value_mem _ _)⟩,?_⟩
  simp only [weighted,Finset.sum_apply,Pi.smul_apply]

def index (d k : ℕ) : Fin (d*k) ≃ Fin d × Fin k := finProdFinEquiv.symm

omit [Fintype G] in
lemma product_eq {z : Fin d → G → Fin k → ℚ} {t : Fin d → G → ℝ}
    {A : Fin d → (Fin k → ℚ) →ₗ[ℚ] ℝ}
    (he : ∀ i x, P i x = A i (z i x) + t i x)
    (hψ : ∀ a b i, defect ψ a b i = (ω a b i : ℚ)) (x₀ a x : G) :
    weighted P (ω a (x-x₀)) x =
      productRows (fun h => horiz ψ x₀ (index d k h).1)
        (fun h u => z (index d k h).1 u (index d k h).2)
        (fun h u => ψ u (index d k h).1)
        (fun h => A (index d k h).1 (Pi.single (index d k h).2 1)) a x +
      weighted t (ω a (x-x₀)) x := by
  have hex (i) : A i (z i x) = ∑ j, z i x j • A i (Pi.single j 1) := by
    have h : z i x = ∑ j, z i x j • (Pi.single j (1:ℚ) : Fin k → ℚ) := by
      simp only [← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]
    conv_lhs => rw [h,map_sum]
    simp only [map_smul]
  let f := fun h : Fin d × Fin k =>
    ((ω a (x-x₀) h.1 : ℚ) * z h.1 x h.2) • A h.1 (Pi.single h.2 1)
  simp only [weighted,productRows,Finset.sum_apply,Pi.smul_apply,horiz_eq hψ,he,smul_add,sum_add_distrib]
  rw [(index d k).sum_comp f,Fintype.sum_prod_type]
  simp only [f,hex,smul_sum,mul_smul,Int.cast_smul_eq_zsmul]

#print axioms horiz_char
#print axioms product_eq


def productBits (m : ℕ) :=
  (m+1) + m^5000000 + m*m^700000 + ((m+2)*m + (2000000*m)*m)

set_option exponentiation.threshold 5000001 in
/-- Expand all fixed functions, after removing the variable function.
The total weighted tag set is absorbed into the row error. -/
theorem products (hm : 2 ≤ m) (hp : Nat.Prime p) (hlarge : 2^(m^50) < p)
    (hann : ∀ x : G, p • x = 0) (h : WeightedRows m g) : Products (productBits m) g := by
  obtain ⟨d,hd,P,ω,ψ,U,C,x₀,hP,hω,hψ,hb,hU,hC,hg⟩ := h
  choose z A t hz hz' hi _ ht _ he using
    fun i => Short.Lift.linear_lifts_padded hm hp hlarge (e := 1) (by simpa using hann) (P i) (hP i)
  obtain ⟨S,hS,hs⟩ := tag_sum ht hd
  let k := m^700000
  let e := index d k
  let X := fun j => horiz ψ x₀ (e j).1
  let Y := fun j u => z (e j).1 u (e j).2
  let l := fun j u => ψ u (e j).1
  let α := fun j => A (e j).1 (Pi.single (e j).2 1)
  have hm₁ : m+1 ≤ productBits m := by unfold productBits; omega
  have hm₂ : m^5000000 ≤ productBits m := by unfold productBits; omega
  have hmk : m*k ≤ productBits m := by unfold k productBits; omega
  refine ⟨d*k,(Nat.mul_le_mul_right k hd).trans hmk,X,Y,l,α,U,fun a => C a + S,
    fun i => (horiz_char hψ hb x₀ (e i).1).mono hm₁,?_,
    fun i => horiz_int hψ x₀ (e i).1,
    fun i a => (hb a _).trans (pow_le_pow_right₀ (by norm_num) ((Nat.le_succ m).trans hm₁)),
    fun a => (hU a).mono ((Nat.le_succ m).trans hm₁),
    fun a => ((hC a).add hS).mono (by unfold productBits; omega),?_⟩
  · intro i
    refine ⟨?_,fun _ => (hz' _ _ _).trans (pow_le_pow_right₀ (by norm_num) hm₂),fun x y =>
      hi (e i).1 x y (e i).2⟩
    exact congrFun (hz (e i).1) (e i).2
  · apply le_trans _ hg
    apply pr_mono
    rintro ⟨x,a⟩ hbad hy
    apply hbad
    have h' := add_mem_add hy (hs _ (hω a (x-x₀)) x)
    have hsum : weighted P (ω a (x-x₀)) x =
        productRows X Y l α a x + weighted t (ω a (x-x₀)) x :=
      product_eq he hψ x₀ a x
    convert h' using 1
    dsimp only
    rw [hsum]
    abel

#print axioms products

end Cyclic.Partners.Strip
end
