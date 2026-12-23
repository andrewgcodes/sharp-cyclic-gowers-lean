import OrdersRectExactFourHalve
import OrdersRectExactFourLocal

/-! The slope enlargement gives bounded representatives for every
retained test at once. Evaluating on actual points suffices for both
the Freiman identity and the second comparison. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

variable {I : Type} {p r s d A C n t : ℕ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Q : I → BiAffine r s} {Y' : ZMod p → Vec (s+d)} {T : Finset I}
  {χ : Fin s → ZMod p} {B : Set (Slope χ)}

def dot (w : Vec s) : Functional s := ∑ i, w i • (LinearMap.proj i : Functional s)

lemma dot_apply (w y : Vec s) : dot w y = ∑ i, w i * y i := by
  simp [dot,LinearMap.sum_apply]

lemma small_dot (hs : s ≤ n) {w : Vec s} (hw : ‖w‖ ≤ (2:ℝ)^n) :
    SmallForm n (dot w) := by
  intro y
  rw [dot_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : (s:ℝ) ≤ 2^n := by exact_mod_cast hs.trans Nat.lt_two_pow_self.le
  calc
    ∑ i, |w i * y i| ≤ ∑ _i : Fin s, (2:ℝ)^n * ‖y‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm w i).trans hw))
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm y i)) (abs_nonneg _) (by positivity)
    _ = (s:ℝ) * (2^n * ‖y‖) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ 2^n * (2^n * ‖y‖) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [←mul_assoc,←pow_add,two_mul]

def diff (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : I → BiAffine r s) (i₀ : I) (a x : ZMod p) (i : I) :=
  value Z Y Q a x i - value Z Y Q a x i₀

lemma diff_freiman {S : ZMod p → Prop} (h : Freiman S Z)
    (Y : ZMod p → Vec s) (Q : I → BiAffine r s) (i₀ : I) (x : ZMod p) (i : I) :
    Freiman S (fun a => diff Z Y Q i₀ a x i) := by
  intro a b c d ha hb hc hd he
  change value Z Y Q a x i - value Z Y Q a x i₀ + (value Z Y Q b x i - value Z Y Q b x i₀)
    = value Z Y Q c x i - value Z Y Q c x i₀ + (value Z Y Q d x i - value Z Y Q d x i₀)
  unfold value
  rw [sub_add_sub_comm,sub_add_sub_comm ((Q i).eval (Z c) (Y x)),
    freiman_eval h (Q i) (Y x) _ _ _ _ ha hb hc hd he,
    freiman_eval h (Q i₀) (Y x) _ _ _ _ ha hb hc hd he]

def actual (n : ℕ) (B : Set (Slope χ)) (Y' : ZMod p → Vec (s+d)) :=
  ∀ v, slopeMk χ v ∈ B → ∃ w : Vec (s+d), ‖w‖ ≤ (2:ℝ)^n ∧
    ∀ x, Whole ((∑ i : Fin s, v i * Y' x (i.castAdd d)) - dot w (Y' x))

lemma raw_slope (hy : ∀ x i, Y' x (i.castAdd d) = Y x i)
    (hs : s+d ≤ n) (ha : actual n B Y')
    {a : ZMod p} (h : deltas (fun i => slopeMk χ (coeff (Q i) (Z a))) T ⊆ B)
    {i₀ : I} (h₀ : i₀ ∈ T) (i : I) (hi : i ∈ T) :
    ∃ L : Functional (s+d), SmallForm n L ∧ ∀ x y,
      Whole ((diff Z Y Q i₀ a x i - diff Z Y Q i₀ a y i) - L (Y' x - Y' y)) := by
  let v := coeff (Q i) (Z a) - coeff (Q i₀) (Z a)
  have hv : slopeMk χ v ∈ B := by
    unfold v; rw [map_sub]; exact h ⟨i,hi,i₀,h₀,rfl⟩
  obtain ⟨w,hw,he⟩ := ha _ hv
  refine ⟨dot w,small_dot hs hw,fun x y => ?_⟩
  have h' := whole_sub (he x) (he y)
  simp only [hy,v,Pi.sub_apply,sub_mul,sum_sub_distrib] at h'
  simp only [diff,value,formula,map_sub]
  convert h' using 1
  abel

lemma raw_family (E : ZMod p → Prop) {S : ZMod p → Prop}
    (hy : ∀ x i, Y' x (i.castAdd d) = Y x i)
    (hs : s+d ≤ n) (ha : actual n B Y')
    (h : ∀ a, S a → deltas (fun i => slopeMk χ (coeff (Q i) (Z a))) T ⊆ B)
    {i₀ : I} (h₀ : i₀ ∈ T) :
    ∃ w, Raw n S E Y' T (diff Z Y Q i₀) w := by
  have all (a i) : ∃ L : Functional (s+d), SmallForm n L ∧ (i ∉ T → L = 0) ∧
      (S a → i ∈ T → ∀ x y, Whole ((diff Z Y Q i₀ a x i - diff Z Y Q i₀ a y i) -
        L (Y' x - Y' y))) := by
    by_cases hm : S a ∧ i ∈ T
    · obtain ⟨L,hL,he⟩ := raw_slope hy hs ha (h a hm.1) h₀ i hm.2
      exact ⟨L,hL,fun hn => (hn hm.2).elim,fun _ _ => he⟩
    exact ⟨0,fun x => by rw [LinearMap.zero_apply,abs_zero]; positivity,
      fun _ => rfl,fun hx hi => (hm ⟨hx,hi⟩).elim⟩
  choose w hw h₁ h₂ using all
  exact ⟨w,fun a _ i => hw a i,fun a _ i h => h₁ _ _ h,fun a ha i hi x y _ _ => h₂ a i ha hi x y⟩

#print axioms raw_family
end Cyclic.Orders.NearFour.Exact.Axis
end
