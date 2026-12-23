import DescentSharp

/-! A single integer encoding simultaneously detects the rank obstruction
and separates all n-term sums of the digit tensors. -/
noncomputable section
namespace Cyclic.DescentSide
open Counting DescentSharp Finset Denom.Exact
open scoped Classical
set_option autoImplicit false

variable {n b B : ℕ}

def tensorSum (X : Fin n → Grid n b) (a : Index n) := ∑ i, term a (X i)

def reading (X : Fin n → Grid n b) : (Index n → ℚ) →ₗ[ℚ] ℚ where
  toFun c := ∑ a, c a * tensorSum X a
  map_add' c d := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

lemma reading_single (X : Fin n → Grid n b) (a : Index n) :
    reading X (Pi.single a 1) = tensorSum X a := by
  simp [reading,Pi.single_apply]

lemma reading_label (X : Fin n → Grid n b) (w : Index n → ℤ) :
    reading X (rational w) = ∑ i, (label w (X i) : ℚ) := by
  change (∑ a, rational w a * tensorSum X a) = _
  simp only [tensorSum,mul_sum,cast_label,bilinear]
  rw [sum_comm]

abbrev Pair (n b : ℕ) :=
  {u : (Fin n → Grid n b) × (Fin n → Grid n b) // tensorSum u.1 ≠ tensorSum u.2}

def exception (p : Pattern n b B ⊕ Pair n b) : Submodule ℚ (Index n → ℚ) :=
  Sum.elim bad (fun u : Pair n b => (reading u.val.1 - reading u.val.2).ker) p

theorem proper (p : Pattern n b B ⊕ Pair n b) : exception p ≠ ⊤ := by
  rcases p with p | ⟨⟨X,Y⟩,h⟩
  · exact bad_proper p
  intro he
  apply h
  funext a
  have hz : Pi.single a 1 ∈ (reading X - reading Y).ker := by
    rw [show (reading X - reading Y).ker = ⊤ from he]
    exact Submodule.mem_top
  simpa only [LinearMap.mem_ker,LinearMap.sub_apply,reading_single,sub_eq_zero] using hz

def Separates (b : ℕ) (w : Index n → ℤ) : Prop :=
  ∀ X Y : Fin n → Grid n b, (∑ i, (label w (X i) : ℚ)) = ∑ i, (label w (Y i) : ℚ) →
    tensorSum X = tensorSum Y

def Rank (b B : ℕ) (w : Index n → ℤ) : Prop :=
  ∀ (E : Set (Grid n b)), DescentSharp.Dense E →
    ∀ (d : ℕ) (P : Fin d → ℚ), (∀ x ∈ E, IBox B P (label w x : ℚ)) → n^2 ≤ d

lemma rank_of_avoid {w : Index n → ℤ} (h : ∀ p : Pattern n b B, rational w ∉ bad p) :
    Rank b B w := by
  intro E hE d P hP
  by_contra! hd
  choose z hz he using fun x : E => hP x.val x.property
  let c : E → Fin d → Coeff B := fun x i => coeffOf (hz x i)
  apply h ⟨⟨E,hE⟩,⟨d,hd⟩,c⟩
  change eval E (rational w) ∈ (table c).range
  refine ⟨P,?_⟩
  funext x
  change (∑ i, P i * ((z x i : ℤ) : ℚ)) = bilinear (rational w) x.val
  rw [← cast_label,he]
  unfold ev
  apply sum_congr rfl
  intro i _
  rw [zsmul_eq_mul,mul_comm]

theorem encode_both (n b B : ℕ) :
    ∃ w : Index n → ℤ, Rank b B w ∧ Separates b w := by
  obtain ⟨c,hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (exception (n := n) (b := b) (B := B)) proper
  obtain ⟨k,w,hk,he⟩ := integral_multiple c
  have hw : ∀ p : Pattern n b B ⊕ Pair n b, rational w ∉ exception p :=
    fun p => by rw [he,(exception p).smul_mem_iff hk]; exact hc p
  refine ⟨w,rank_of_avoid (fun p => hw (.inl p)),?_⟩
  intro X Y h
  by_contra hn
  apply hw (.inr ⟨(X,Y),hn⟩)
  change rational w ∈ (reading X - reading Y).ker
  rw [LinearMap.mem_ker,LinearMap.sub_apply,reading_label,reading_label,sub_eq_zero]
  exact h

#print axioms encode_both

end Cyclic.DescentSide
