import PartnersRankIndividual
import PartnersObserved

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false
open Network.Compare Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n L a b c d e k r j m : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z : Forms (X d)} {A F : Finset V}
  {E : Triple H → Prop} {p q u : H → H → Map d V} {π : Map d (X d)}

def copies (d : ℕ) (W : Fin r → V) :=
  flatten (fun i j => Pi.single i (W j) : Fin d → Fin r → (Fin d → V))

omit [Module ℚ V] in
lemma read_old {W : Fin r → V} {f : Fin d → V} (h : RBox b (copies d W) f) (i : Fin d) :
    RBox b W (f i) := by
  obtain ⟨D,z,hp,hD,hz,he⟩ := h
  let v (i : Fin d) (j : Fin r) := z (finProdFinEquiv (i,j))
  have hv : flatten v = z := by
    funext l
    simp only [v,flatten,Prod.mk.eta,Equiv.apply_symm_apply]
  refine ⟨D,v i,hp,hD,fun j => hz (finProdFinEquiv (i,j)),?_⟩
  rw [copies,← hv,ev_flatten] at he
  have hi := congrFun he i
  simp only [Pi.smul_apply,Finset.sum_apply,ev] at hi
  rw [Fintype.sum_eq_single i] at hi
  · simpa only [Pi.single_eq_same,ev] using hi
  · intro l hl
    simp [Ne.symm hl]

omit [Module ℚ V] in
lemma read_both {W : Fin r → V} {Q : Fin j → Fin d → V} {f : Fin d → V}
    (h : ∃ v w, f = v+w ∧ RBox b (copies d W) v ∧ IBox b Q w) (i : Fin d) :
    RBox (b+b+1) (Fin.append W (stack Q)) (f i) := by
  obtain ⟨v,w,rfl,hv,hw⟩ := h
  exact ((read_old hv i).left (stack Q)).add (append_right W (read_column hw.rational i))

def matrixBudget (b m : ℕ) := alphabet m + m*m + ((m^10)^b+1)*m
def columnBits (c b m : ℕ) := (matrixBudget b m)^c + (matrixBudget b m)^c + 1

/-- The d positions of the original error list all collapse back onto
that same list. Only the new matrices give rise to d new columns each. -/
theorem sharp_slice (hMix : MixedAt a c)
    (hm : 2 ≤ m) (hd : d ≤ m) (hr : r ≤ m)
    (hk : 2 ≤ K) (hkl : K ≤ 2^L) (hl : 1 ≤ L) (hlm : L ≤ m)
    (ha : A.card ≤ 2^m) (hf : F.card ≤ 2^m)
    (hp : ∀ i, S i → BoundedColumns A (P i))
    (he : 1/K^a ≤ pr E) (hes : ∀ t, E t → S t.1)
    (hz : ShortForms (2^m) Z)
    (hv : ∀ t, E t → Valid m b F U P A₁ A₂ A₃ Z (unary₁ p) (unary₂ q) (unary₃ u) t) :
    ∃ (s : H) (π : Map d (X d)) (Y : H → Prop) (j : ℕ) (Q : Fin j → V),
      (∀ z ∈ Z.dualCoannihilator, π z = z) ∧
      size H / K^c ≤ num Y ∧ j ≤ r+d*(c*L) ∧
      (∀ v, RBox m (U s) v → RBox m Q v) ∧
      ∀ x, Y x → S x ∧ Factors (p x s) (A₁ x) ∧
        ∀ i, RBox (columnBits c b m) Q (columns π (P x - p x s) i) := by
  obtain ⟨s,hs⟩ := one_total E
  obtain ⟨π,hπ,hπ₀,hπ'⟩ := projection hm hd hz
  let C := fun x => S x ∧ Piece F (A₁ x) (p x s)
  let f := fun x => columns π (clipped C (P - fun x => p x s) x)
  let g := fun y => columns π (P y - q y s)
  let j := fun z => columns π (P (s+z) - u (s+z) s)
  let E' := fun z : H × H => E (z.1,z.2,s-z.1-z.2)
  have hα : alphabet m ≤ matrixBudget b m := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hM := (le_alphabet m).trans hα
  have hf' : len (values f) ≤ 2^(matrixBudget b m) :=
    (alphabet_bound (S := C) π hd ha hf (fun x => p x s) (fun x h =>
      ⟨hp x h.1,h.2.2⟩)).trans (pow_le_pow_right₀ (by norm_num) hα)
  have hj (x y : H) (h : E' (x,y)) :
      C x ∧ RBox (((m^10)^b+1)*m) (copies d (U s)) (f x + g y + j (0-x-y)) := by
    have ht : total (x,y,s-x-y) = s := by unfold total; dsimp; abel
    have ht' := (hv (x,y,s-x-y) h).first
    rw [unary₁,ht] at ht'
    have hc : C x := ⟨hes _ h,ht'⟩
    refine ⟨hc,?_⟩
    simp only [f,clipped,if_pos hc,Pi.sub_apply,j,show s+(0-x-y) = s-x-y by abel]
    exact matrix_word ht (hv _ h) hd hπ hπ'
  have hk' : d*r ≤ matrixBudget b m := (Nat.mul_le_mul hd hr).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  obtain ⟨Y,k,Q,hy,hY,hk,hQ⟩ := hMix (hm.trans hM) hl (hlm.trans hM) hk hkl
    (Nat.le_add_left _ _) hk' C f g j E' (copies d (U s)) hf' (he.trans hs) hj
  refine ⟨s,π,Y,r+d*k,Fin.append (U s) (stack Q),hπ₀,hY,
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _,fun _ h => h.left _,?_⟩
  intro x hx
  have hc := hy x hx
  have ht := hQ x hx
  simp only [f,clipped,if_pos hc,Pi.sub_apply] at ht
  exact ⟨hc.1,hc.2.1,read_both ht⟩

#print axioms read_old
#print axioms sharp_slice

end Cyclic.Partners.Rank
end
