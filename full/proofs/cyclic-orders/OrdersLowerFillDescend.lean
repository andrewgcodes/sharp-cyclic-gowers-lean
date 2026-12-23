import OrdersLowerFillIntegrate

/-! Symmetrization preserves the split laws, at a cost depending only
on the number of arguments. These laws give the two-slot cocycle
condition one order lower. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Function Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n N D T : ℕ} {V : Type} [AddCommGroup V] {B : Balls V}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def count (n : ℕ) := Fintype.card (Perm n)

variable {R : Table b (n+1) V} {P : Table b n V}

section Average
variable [Module ℚ V]

def average (n : ℕ) (f : Perm n → V) := (count n:ℚ)⁻¹ • ∑ σ, f σ

def symmetrize (P : Table b n V) : Table b n V :=
  fun x => average n fun σ => P (x ∘ σ)

lemma average_sub (f g : Perm n → V) :
    average n (fun σ => f σ - g σ) = average n f - average n g := by
  rw [average,average,average,sum_sub_distrib,smul_sub]

lemma average_const (n : ℕ) (v : V) : average n (fun _ => v) = v := by
  have h : (count n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [average,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ h v

lemma symmetrize_sym (P : Table b n V) : Symmetric (symmetrize P) := by
  intro σ x
  unfold symmetrize average
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)

lemma average_near (hB : Short.Lift.Stable B) {f : Perm n → V}
    (h : ∀ σ, B.near D (f σ)) : B.near (count n * D) (average n f) := by
  have he := near_sum univ f (fun σ _ => h σ)
  rw [card_univ] at he
  exact hB _ he

lemma average_close (hB : Short.Lift.Stable B) {f : Perm n → V} {v : V}
    (h : ∀ σ, B.near D (f σ - v)) : B.near (count n * D) (average n f - v) := by
  have he := average_near hB (f := fun σ => f σ - v) h
  rwa [average_sub,average_const] at he

lemma Fits.average (hB : Short.Lift.Stable B) (h : Fits B D N R P) (hs : Symmetric R) :
    Fits B (count n * D) N R (symmetrize P) := by
  intro x i a c hx ha hc
  let f (s : L b) (σ : Perm n) := P (update x i s ∘ σ)
  have he (σ : Perm n) :
      B.near D (f (a+c) σ - f a σ - f c σ - pairAt R x i a c) := by
    have he := h (x ∘ σ) (σ.symm i) a c (fun j => hx (σ j)) ha hc
    have ht : pairAt R (x ∘ σ) (σ.symm i) a c = pairAt R x i a c := by
      rw [pairAt,← update_comp_equiv]
      exact hs.freeze a σ _
    simp only [f,update_comp_equiv]
    rwa [ht] at he
  have e := average_close hB (f := fun σ => f (a+c) σ - f a σ - f c σ) he
  rw [average_sub,average_sub] at e
  exact e

end Average

def Normal (B : Balls V) (D N : ℕ) (R : Table b (n+1) V) :=
  ∀ x, Row N x → B.near D (R (push 0 x))

lemma Fits.root {P : Table b (n+1) V} {R : Table b (n+2) V} (h : Fits B D N R P)
    {x : Args b n} (hx : Row N x) {a c : L b} (ha : Box N a) (hc : Box N c) :
    B.near D (delta (fun z => P (push z x)) a c - firstPair R x a c) := by
  simpa only [delta,pairAt,update_push_zero,firstPair] using
    h (push 0 x) 0 a c (box_cons box_zero hx) ha hc

lemma Fits.normal {P : Table b (n+1) V} {R : Table b (n+2) V} (h : Fits B D N R P)
    (hz : Normal B T N R) : Normal B (D+T) N P := by
  intro x hx
  refine change_near (B.inv (B.triangle (h.root hx box_zero box_zero)
    (hz (push 0 x) (box_cons box_zero hx)))) ?_
  simp only [delta,firstPair,zero_add]
  abel

lemma Fits.rule {P : Table b (n+1) V} {R : Table b (n+2) V} (h : Fits B D N R P)
    (hr : Symmetric R) (hp : Symmetric P) : Rule B (D+D) N P := by
  refine ⟨hp,?_⟩
  intro x i hx a c d ha hc hd
  have h₁ := h.root (hx.set i hd) ha hc
  have h₂ := h.root (hx.set i ha) hd hc
  have he : firstPair R (update x i d) a c = firstPair R (update x i a) d c := by
    rw [firstPair,firstPair,hr.first a c,hr.first d c]
    exact (hr.freeze c).pair x i a d
  rw [he] at h₁
  refine change_near (B.minus h₁ h₂) ?_
  have hs := hp.pair x i
  simp only [delta,assoc]
  change pairAt P x i (a+c) d - pairAt P x i a d - pairAt P x i c d - _ -
    (pairAt P x i (d+c) a - pairAt P x i d a - pairAt P x i c a - _) = _
  rw [hs (d+c) a,hs d a,hs c a,add_comm d c]
  abel

#print axioms Fits.rule
end Cyclic.Orders.Agreement.Primitive
end
