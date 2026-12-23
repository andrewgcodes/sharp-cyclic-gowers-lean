import PartnersReplace
import DenomExactInterop

/-! One total. Each projected map is recorded by its d columns. Projection
is fixed, so the alphabet is bounded before applying the projection. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

open Denom.Exact (RBox flatten metricLoss metricLength mixed_box)
variable {a : ℕ} {A : Finset V} {p q u : H → H → Map d V}
  {π : Map d (X d)}

def columns (π : Map d (X d)) (D : Map d V) (i : Fin d) := D (π (Pi.single i 1))
def clipped (S : H → Prop) (P : H → Map d V) (x : H) := if S x then P x else 0
def alphabet (m : ℕ) := (m+m+1)*m

lemma le_alphabet (m : ℕ) : m ≤ alphabet m :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

omit [AddCommGroup H] in
lemma alphabet_bound (π : Map d (X d)) (hd : d ≤ m) (ha : A.card ≤ 2^m)
    (hl : L.card ≤ 2^m) (G : H → Map d V)
    (h : ∀ x, S x → BoundedColumns A (P x) ∧ BoundedColumns L (G x)) :
    len (values (fun x => columns π (clipped S (P-G) x))) ≤ 2^(alphabet m) := by
  let : DecidableEq (Fin d → V) := fun a b => Classical.propDecidable (a = b)
  let Y := insert (0 : V) (A-L)
  let C := Fintype.piFinset (fun _ : Fin d => Y)
  let f : (Fin d → V) → (Fin d → V) := fun c i => ∑ j, π (Pi.single i 1) j • c j
  have hy : Y.card ≤ 2^(m+m+1) := by
    apply (card_insert_le _ _).trans
    have hv := card_sub_le (s := A) (t := L)
    have hu := hv.trans (Nat.mul_le_mul ha hl)
    rw [← pow_add] at hu
    rw [pow_succ,mul_two]
    exact Nat.add_le_add hu Nat.one_le_two_pow
  have hc : C.card ≤ 2^(alphabet m) := by
    simp only [C,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    apply (Nat.pow_le_pow_left hy d).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)
  have hsub : values (fun x => columns π (clipped S (P-G) x)) ⊆ C.image f := by
    apply image_subset_iff.mpr
    intro x _
    let D := clipped S (P-G) x
    refine mem_image.mpr ⟨fun j => D (Pi.single j 1),Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro j
      by_cases hx : S x
      · rw [show D = P x - G x by simp [D,clipped,hx],LinearMap.sub_apply]
        exact mem_insert_of_mem (sub_mem_sub ((h x hx).1 j) ((h x hx).2 j))
      · simp [D,clipped,hx,Y]
    · exact funext fun i => (expand D (π (Pi.single i 1))).symm
  have hh := (card_le_card hsub).trans (card_image_le.trans hc)
  unfold len
  exact_mod_cast hh

def matrixRank (a m : ℕ) := m*m + (1 + metricLength a (alphabet m))
def matrixBits (a b m : ℕ) := (((m^10)^b + 1)*m + 1) * (64*metricLength a (alphabet m)) + 1

omit [Fintype H] in
lemma matrix_word {x y z s : H} (ht : total (x,y,z) = s)
    (h : Valid m b L U P A₁ A₂ A₃ Z (unary₁ p) (unary₂ q) (unary₃ u) (x,y,z))
    (hd : d ≤ m) (hπ : ∀ z, π z ∈ Z.dualCoannihilator)
    (hπ' : ∀ i, SmallVec (2^(m^10)) (π (Pi.single i 1))) :
    RBox (((m^10)^b + 1)*m) (flatten
      (fun i j => Pi.single i (U s j) : Fin d → Fin r → (Fin d → V)))
      (columns π (P x - p x s) + columns π (P y - q y s) + columns π (P z - u z s)) := by
  refine (RBox.vec (b := (m^10)^b) (U s) _ ?_).mono (Nat.mul_le_mul_left _ hd)
  intro i
  have hr := h.rem _ (Nat.le_self_pow (by decide : 10 ≠ 0) m) _ (hπ _) (hπ' i)
  simp only [residual, sumMap, unary₁, unary₂, unary₃,ht, LinearMap.add_apply,
    LinearMap.sub_apply] at hr
  simp only [columns,Pi.add_apply,LinearMap.sub_apply]
  change RBox _ _ _ at hr
  convert hr using 1
  abel

#print axioms alphabet_bound
#print axioms matrix_word


/-- Fix a total of large mass, project to the common annihilator, and use
the rational-box word metric on the entire matrix at once. -/
theorem one_slice (hm : 2 ≤ m) (hd : d ≤ m) (hr : r ≤ m)
    (hk : 2 ≤ K) (hkm : K ≤ 2^m) (hpos : 1 ≤ a)
    (ha : A.card ≤ 2^m) (hl : L.card ≤ 2^m)
    (hp : ∀ i, S i → BoundedColumns A (P i))
    (he : 1/K^a ≤ pr E) (hes : ∀ t, E t → S t.1)
    (hz : ShortForms (2^m) Z)
    (hv : ∀ t, E t → Valid m b L U P A₁ A₂ A₃ Z (unary₁ p) (unary₂ q) (unary₃ u) t) :
    ∃ (s : H) (π : Map d (X d)) (Y : H → Prop) (j : ℕ) (Q : Fin j → Fin d → V),
      (∀ z ∈ Z.dualCoannihilator, π z = z) ∧
      size H / K^(metricLoss a) ≤ num Y ∧ j ≤ matrixRank a m ∧
      ∀ x, Y x → S x ∧ Factors (p x s) (A₁ x) ∧
        RBox (matrixBits a b m) Q (columns π (P x - p x s)) := by
  obtain ⟨s,hs⟩ := one_total E
  obtain ⟨π,hπ,hπ₀,hπ'⟩ := projection hm hd hz
  let C := fun x => S x ∧ Piece L (A₁ x) (p x s)
  let f := fun x => columns π (clipped C (P - fun x => p x s) x)
  let g := fun y => columns π (P y - q y s)
  let j := fun z => columns π (P (s+z) - u (s+z) s)
  let F := fun z : H × H => E (z.1,z.2,s-z.1-z.2)
  let D := flatten (fun i j => Pi.single i (U s j) : Fin d → Fin r → (Fin d → V))
  have hf : len (values f) ≤ 2^(alphabet m) :=
    alphabet_bound (S := C) π hd ha hl (fun x => p x s) (fun x h => ⟨hp x h.1,h.2.2⟩)
  have hj (x y : H) (h : F (x,y)) :
      C x ∧ RBox (((m^10)^b+1)*m) D (f x + g y + j (0-x-y)) := by
    have ht : total (x,y,s-x-y) = s := by unfold total; dsimp; abel
    have ht' := (hv (x,y,s-x-y) h).first
    rw [unary₁,ht] at ht'
    have hc : C x := ⟨hes _ h,ht'⟩
    refine ⟨hc,?_⟩
    simp only [f,clipped,if_pos hc,Pi.sub_apply,j,show s+(0-x-y) = s-x-y by abel]
    exact matrix_word ht (hv _ h) hd hπ hπ'
  obtain ⟨Y,k,Q,hy,hY,hk,hQ⟩ := mixed_box C f g j F D (((m^10)^b+1)*m) hpos
    (hm.trans (le_alphabet m)) hk
    (hkm.trans (pow_le_pow_right₀ (by norm_num) (le_alphabet m))) hf (he.trans hs) hj
  refine ⟨s,π,Y,k,Q,hπ₀,hY,hk.trans (Nat.add_le_add_right (Nat.mul_le_mul hd hr) _),?_⟩
  intro x hx
  have hc := hy x hx
  have ht := hQ x hx
  simp only [f,clipped,if_pos hc,Pi.sub_apply] at ht
  exact ⟨hc.1,hc.2.1,ht⟩

#print axioms one_slice

end Cyclic.Partners
end
