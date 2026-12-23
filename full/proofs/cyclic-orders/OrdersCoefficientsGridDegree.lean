import OrdersCoefficients

/-! Restriction of a separately affine Boolean table to diagonal bits
has degree at most the number of blocks. No divisions are used. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Grid
open Finset Completion
open scoped Classical BigOperators
set_option autoImplicit false
variable {k s r : ℕ} {V : Type} [AddCommGroup V]

lemma low_add {f g : Word k → V} (hf : low s f) (hg : low s g) :
    low s (fun w => f w + g w) := by
  rw [low_iff] at *
  intro w hw
  have h : variation (fun w => f w + g w) w = variation f w + variation g w := by
    simp only [variation,smul_add,sum_add_distrib]
  rw [h,hf _ hw,hg _ hw,add_zero]

lemma low_sub {f g : Word k → V} (hf : low s f) (hg : low s g) :
    low s (fun w => f w - g w) := by
  rw [low_iff] at *
  intro w hw
  rw [variation_sub,hf _ hw,hg _ hw,sub_zero]

lemma low_sum (f : Fin k → Word k → V) (hf : ∀ i, low s (f i)) :
    low s (fun w => ∑ i, f i w) := by
  rw [low_iff]
  intro w hw
  simp only [variation,smul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => low_iff.mp (hf i) w hw

lemma low_bit {f : Word k → V} (hf : low s f) (i : Fin k) :
    low (s+1) (fun w => if i ∈ w then f w else 0) := by
  let g := fun w => if i ∈ w then f w else 0
  have hz (w : Word k) (hi : i ∉ w) : variation g w = 0 := by
    apply sum_eq_zero
    intro u hu
    simp only [g,if_neg (show i ∉ u from fun h => hi (mem_powerset.mp hu h)),smul_zero]
  rw [low_iff] at hf ⊢
  intro w hw
  change variation g w = 0
  by_cases h : i ∈ w
  · have he := variation_insert g (notMem_erase i w)
    have hh := variation_insert f (notMem_erase i w)
    rw [insert_erase h,hz _ (notMem_erase _ _)] at he
    rw [insert_erase h,hf w (by omega),
      hf (w.erase i) (by rw [card_erase_of_mem h]; omega)] at hh
    have ha : (fun t => g (insert i t)) = (fun t => f (insert i t)) := by simp [g]
    rw [he,ha,← hh]
  exact hz w h

def mask (S : Finset (Fin s)) (b : Fin s → Word k) (w : Word k) (i : Fin s) :=
  if i ∈ S then w else b i

lemma expand (h : Word k → V)
    (hh : ∀ w i, i ∉ w → h (insert i w) + h ∅ = h w + h {i}) (w : Word k) :
    h w = h ∅ + ∑ i, if i ∈ w then h {i} - h ∅ else 0 := by
  rw [← sum_filter,show univ.filter (fun i => i ∈ w) = w by ext; simp]
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [sum_insert hi]
    have e := hh w i hi
    rw [ih] at e
    rw [eq_sub_of_add_eq e]
    abel

def affine (g : (Fin s → Word k) → V) :=
  ∀ (b : Fin s → Word k) (i : Fin s) (w : Word k) (j : Fin k), j ∉ w →
    g (Function.update b i (insert j w)) + g (Function.update b i ∅) =
    g (Function.update b i w) + g (Function.update b i {j})

theorem mask_low {g : (Fin s → Word k) → V} (h : affine g) (S : Finset (Fin s))
    (b : Fin s → Word k) : low (S.card+1) (fun w => g (mask S b w)) := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    rw [low_iff,card_empty]
    intro w hw
    obtain ⟨j,hj⟩ := card_pos.mp hw
    have hz := variation_insert (fun u : Word k => g (mask ∅ b u)) (notMem_erase j w)
    have hc (u : Word k) : mask ∅ b u = b := by funext i; simp [mask]
    simp only [insert_erase hj,hc,sub_self] at hz
    simpa only [hc] using hz
  | @insert i S hi ih =>
    let f := fun (a : Word k) w => g (mask S (Function.update b i a) w)
    have hf (a) : low (S.card+1) (f a) := ih _
    have he (w : Word k) :
        g (mask (insert i S) b w) = f ∅ w + ∑ j, if j ∈ w then f {j} w - f ∅ w else 0 := by
      have hu (a : Word k) : mask S (Function.update b i a) w =
          Function.update (mask S b w) i a := by
        funext t
        by_cases ht : t = i
        · subst t; simp [mask,hi]
        · simp [mask,ht]
      have hv : mask (insert i S) b w = Function.update (mask S b w) i w := by
        funext t
        by_cases ht : t = i
        · subst t; simp [mask]
        · simp [mask,ht]
      simp only [hv,f,hu]
      exact expand (fun a => g (Function.update (mask S b w) i a)) (h _ i) w
    rw [card_insert_of_notMem hi,funext he]
    have h₀ : low (S.card+1+1) (f ∅) :=
      low_iff.mpr fun w hw => low_iff.mp (hf _) w (by omega)
    refine low_add h₀ (low_sum (fun j w => if j ∈ w then f {j} w - f ∅ w else 0) ?_)
    exact fun j => low_bit (low_sub (hf _) (hf _)) j

theorem diagonal {g : (Fin s → Word k) → V} (h : affine g) :
    low (s+1) (fun w => g (fun _ => w)) := by
  have he (w : Word k) : mask univ (fun _ : Fin s => ∅) w = fun _ => w := by
    funext i; simp [mask]
  simpa only [he,card_univ,Fintype.card_fin] using mask_low h univ (fun _ => ∅)

#print axioms diagonal
end Cyclic.Orders.Coefficients.Grid
end
