import NetworkDilationWeak
import NetworkDilationInterval

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {X Y Z : Type} [Fintype X]
abbrev cnt (f : X → Y) : ℕ := (values f).card

lemma cnt_comp (f : X → Y) (g : Y → Z) : cnt (g ∘ f) ≤ cnt f := value_factor f g

lemma cnt_pre [Fintype Y] (g : X → Y) (f : Y → Z) : cnt (fun x => f (g x)) ≤ cnt f :=
  card_values _ (values f) (fun _ => Cube.value_mem _ _)

lemma cnt_inj (f : X → Y) {g : Y → Z} (hg : Function.Injective g) :
    cnt f = cnt (fun x => g (f x)) := by
  unfold cnt values
  change _ = (univ.image (g ∘ f)).card
  rw [← image_image,card_image_of_injective _ hg]

lemma cnt_add {f g : X → V} (hf : cnt f ≤ n) (hg : cnt g ≤ m) :
    cnt (fun x => f x + g x) ≤ n*m :=
  (joint_values f g (· + ·)).trans (Nat.mul_le_mul hf hg)

lemma cnt_sub {f g : X → V} (hf : cnt f ≤ n) (hg : cnt g ≤ m) :
    cnt (fun x => f x - g x) ≤ n*m :=
  (joint_values f g (· - ·)).trans (Nat.mul_le_mul hf hg)

lemma cnt_map {f : X → Y} (g : Y → Z) (hf : cnt f ≤ n) :
    cnt (fun x => g (f x)) ≤ n := (value_factor f g).trans hf

lemma cnt_const (c : Y) : cnt (fun _ : X => c) ≤ 1 :=
  (card_values _ {c} (fun _ => mem_singleton_self _)).trans_eq (card_singleton _)

lemma cnt_len {f : X → Y} : cnt f ≤ n ↔ len (values f) ≤ (n:ℝ) :=
  Nat.cast_le.symm

lemma cnt_pow {f : X → Y} : cnt f ≤ 2^n ↔ len (values f) ≤ (2:ℝ)^n := by
  rw [cnt_len]
  push_cast
  rfl

local instance : Fact (0 < (1:ℚ)) := ⟨by norm_num⟩

def rep (x : Tor d) : Q d := fun i => (AddCircle.equivIco (1:ℚ) 0 (x i)).val

lemma rep_bound (x : Tor d) : Bound 1 (rep x) := by
  intro i
  have h := (AddCircle.equivIco (1:ℚ) 0 (x i)).property
  rw [rep,abs_of_nonneg h.1]
  exact h.2.le.trans_eq (zero_add _)

lemma res_rep (x : Tor d) : res d (rep x) = x :=
  funext fun _ => AddCircle.coe_equivIco

lemma Bound.scale {x : Q d} (hx : Bound B x) (n : ℕ) : Bound (n*B) (n • x) := by
  intro i
  rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)

lemma integral_count (z : X → Q d) (hi : ∀ x, Integral (z x)) (hb : ∀ x, Bound m (z x)) :
    cnt z ≤ (2*m+1)^d := by
  let S := Icc (-(m:ℤ)) (m:ℤ)
  let F := Fintype.piFinset (fun _ : Fin d => S)
  have hs : S.card = 2*m+1 := by unfold S; rw [Int.card_Icc]; omega
  have hf : F.card = (2*m+1)^d := by simp [F,Fintype.card_piFinset,hs]
  refine (card_values _ (F.image rat) ?_).trans (card_image_le.trans_eq hf)
  intro x
  obtain ⟨v,hv⟩ := integral_vec (hi x)
  have hx := hb x
  rw [hv,bound_rat_iff] at hx
  refine mem_image.mpr ⟨v,Fintype.mem_piFinset.mpr ?_,hv.symm⟩
  intro i
  have hh := hx i
  apply mem_Icc.mpr
  constructor <;> omega

theorem divide_char (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hm : 0 < m) (ht : m < p) (χ : H →+ Tor d) :
    ∃ β : H →+ Tor d, ∀ y, m • β y = χ y := by
  have hi := Short.Lift.small_injective hp hann hm ht
  have hs := Finite.surjective_of_injective hi
  choose g hg using hs
  dsimp only at hg
  have h (x y : H) : g (x+y) = g x + g y := by
    apply hi
    change m • g (x+y) = m • (g x + g y)
    rw [smul_add,hg,hg,hg]
  exact ⟨χ.comp (AddMonoidHom.mk' g h),fun y => by
    change m • χ (g y) = χ y
    rw [← map_nsmul,hg]⟩

/-- Replace a rationally scaled character tuple by canonical representatives.
The range bound depends on the small multiplier, never its modular inverse. -/
theorem round_row (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hm : 0 < m) (ht : m < p) (χ : H →+ Tor d) (z : H → Q d)
    (hz : ∀ x, res d (z x) = χ x) (hb : ∀ x, Bound n (z x)) :
    ∃ β : H →+ Tor d, cnt (fun x => z x - m • rep (β x)) ≤ (2*(n+m)+1)^d := by
  obtain ⟨β,hβ⟩ := divide_char hp hann hm ht χ
  refine ⟨β,integral_count _ ?_ ?_⟩
  · intro x
    rw [Integral,map_sub,map_nsmul,hz,res_rep,hβ,sub_self]
  · intro x
    have h := (hb x).sub ((rep_bound (β x)).scale m)
    rwa [mul_one,← Nat.cast_add] at h

variable [Module ℚ V]

theorem round_readout (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hm : 0 < m) (ht : m < p) (χ : H →+ Tor d) (z : H → Q d) (P : Read d V)
    (F : H → V) (hz : ∀ x, res d (z x) = χ x) (hb : ∀ x, Bound n (z x))
    (hF : cnt (fun x => m • F x - P (z x)) ≤ T) :
    ∃ β : H →+ Tor d, cnt (fun x => F x - P (rep (β x))) ≤ T * (2*(n+m)+1)^d := by
  obtain ⟨β,hβ⟩ := round_row hp hann hm ht χ z hz hb
  refine ⟨β,?_⟩
  have hi : Function.Injective (fun y : V => m • y) := by
    intro a b he
    simp only [← Nat.cast_smul_eq_nsmul ℚ] at he
    exact smul_right_injective V (Nat.cast_ne_zero.mpr hm.ne' : (m:ℚ) ≠ 0) he
  rw [cnt_inj _ hi]
  have he := cnt_add hF (cnt_map P hβ)
  simp only [map_sub,map_nsmul,sub_add_sub_cancel,smul_sub] at he ⊢
  exact he

#print axioms round_readout

end Cyclic.Network.Dilation
end
