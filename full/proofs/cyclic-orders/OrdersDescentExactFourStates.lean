import OrdersDescentExactFourPlane

/-! Prescribe the projected lattice state separately on each
generator. At the corners use sums of these lifts without reducing
their auxiliary entries a second time. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Finset
open Nil (integral integral_zero)
open Guard
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {B W : ℝ} (P : Projection γ χ u q B W M)

def letters (x : ZMod p) (z : Vec m) : Vec (m+u) :=
  pair m u (z,wrap (P.extra (full γ χ x)))

def point (x : ZMod p) (z : Vec m) : Bundle m u q :=
  let a := letters P x z
  let t := wrap (P.R a)
  (a,t,wrap (P.dual t))

def step (y : ZMod p) : Bundle m u q := (seed P y,P.proj (full γ χ y),0)

@[simp] lemma point_vis (x z) : vis (point P x z) = z := by
  simp only [vis,point,letters,LinearEquiv.symm_apply_apply]

def Short (X : Bundle m u q) (c : ℝ) :=
  ‖aux X‖ ≤ c ∧ ‖X.2.1‖ ≤ c ∧ ‖X.2.2‖ ≤ c

lemma point_short (x z) : Short (point P x z) (1/2) := by
  refine ⟨?_,wrap_bound _,wrap_bound _⟩
  simp only [aux,point,letters,LinearEquiv.symm_apply_apply]
  exact wrap_bound _

lemma point_fit (x z) (h : integral (z-chars γ x)) : Fits P x (point P x z) := by
  refine ⟨?_,wrap_int _,wrap_int _⟩
  simp only [point,letters,seed,← map_sub,pair_int,Prod.fst_sub,Prod.snd_sub]
  exact ⟨h,wrap_int _⟩

lemma step_fit (x : ZMod p) (h : ‖full γ χ x‖ ≤ B⁻¹) :
    Fits P x (step P x) ∧ read P (step P x) = (chars γ x,chars γ x) := by
  obtain ⟨h₁,h₂,h₃⟩ := P.small x _ _ (chars_congruent γ x) (chars_congruent χ x) h
  change P.R (seed P x) = P.proj (full γ χ x) at h₁
  change P.act (P.proj (full γ χ x)) = chars γ x at h₂
  constructor
  · refine ⟨?_,?_,?_⟩
    · simp [step]
    · simp [step,h₁]
    · rw [step,zero_sub]
      exact ineg h₃
  apply Prod.ext
  · change vis (step P x) = _
    simp only [vis,step,seed,LinearEquiv.symm_apply_apply]
  change P.act (P.proj (full γ χ x) - ∑ i, (0:Vec q) i • P.basis i) = _
  simpa only [Pi.zero_apply,zero_smul,sum_const_zero,sub_zero] using! h₂

lemma step_norm (hB : 1 ≤ B) (x : ZMod p) : ‖step P x‖ ≤ B*‖full γ χ x‖ := by
  rw [step,Prod.norm_def,Prod.norm_def,seed,pair_norm,Prod.norm_def]
  have hp := (norm_fst_le (full γ χ x)).trans
    (le_mul_of_one_le_left (norm_nonneg _) hB)
  exact max_le (max_le hp (P.extra_bound _)) (max_le (P.proj_bound _)
    (by rw [norm_zero]; exact mul_nonneg (zero_le_one.trans hB) (norm_nonneg _)))

variable {P} {Z : ZMod p → Vec m} {x : ZMod p} {X Y : Bundle m u q}

lemma vis_add (X Y : Bundle m u q) : vis (X+Y) = vis X + vis Y := by
  simp only [vis,Prod.fst_add,map_add]

lemma Short.add {a b : ℝ} (hx : Short X a) (hy : Short Y b) : Short (X+Y) (a+b) := by
  have h₁ : aux (X+Y) = aux X + aux Y := by simp only [aux,Prod.fst_add,map_add,Prod.snd_add]
  rw [Short,h₁,Prod.snd_add,Prod.fst_add,Prod.snd_add]
  exact ⟨norm_add_le_of_le hx.1 hy.1,norm_add_le_of_le hx.2.1 hy.2.1,
    norm_add_le_of_le hx.2.2 hy.2.2⟩

lemma Short.mono {a b : ℝ} (hx : Short X a) (h : a ≤ b) : Short X b :=
  ⟨hx.1.trans h,hx.2.1.trans h,hx.2.2.trans h⟩

variable [NeZero p]

structure Target (P : Projection γ χ u q B W M) (Z : ZMod p → Vec m)
    (n : ℕ) (x : ZMod p) (X : Bundle m u q) : Prop where
  fit : Fits P x X
  choice : Eligible Z x (vis X)
  long : ‖vis X‖ ≤ 5*(2:ℝ)^n
  short : Short X 2

lemma Target.bound (h : Target P Z n x X) : ‖X‖ ≤ 5*(2:ℝ)^n := by
  have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)
  have h₂ : 2 ≤ 5*(2:ℝ)^n := by linarith
  rw [Prod.norm_def,Prod.norm_def,← pair_symm_norm X.1,Prod.norm_def]
  exact max_le (max_le h.long (h.short.1.trans h₂))
    (max_le (h.short.2.1.trans h₂) (h.short.2.2.trans h₂))

lemma targets (P : Projection γ χ u q B W M) (hZ : Lifts n Z)
    (hc : ∀ x, Congruent γ x (Z x)) (x s h t k : ZMod p) :
    let X := point P x (Z x)
    let a := point P h (edge Z s h)
    let b := point P k (edge Z t k)
    Target P Z n x X ∧ Target P Z n (x+h) (X+a) ∧ Target P Z n (x+h+k) (X+a+b) := by
  have he (s h) := point_fit P h _ (show integral (edge Z s h - chars γ h) by
    convert iadd (edge_int hZ s h) (chars_int (hc h)) using 1
    abel)
  have hb := point_fit P x _ (chars_int (hc x))
  have h₀ := point_short P x (Z x)
  have h₁ := point_short P h (edge Z s h)
  have h₂ := point_short P k (edge Z t k)
  refine ⟨⟨hb,?_,?_,h₀.mono (by norm_num)⟩,⟨hb.add (he s h),?_,?_,
    (h₀.add h₁).mono (by norm_num)⟩,⟨(hb.add (he s h)).add (he t k),?_,?_,
    ((h₀.add h₁).add h₂).mono (by norm_num)⟩⟩ <;> simp only [vis_add,point_vis]
  · exact eligible_base _
  · exact (bound hZ _).trans (by linarith [show 0 < (2:ℝ)^n by positivity])
  · exact eligible_one _ _ _
  · exact (norm_add_le_of_le (bound hZ x) (edge_bound hZ s h)).trans
      (by linarith [show 0 < (2:ℝ)^n by positivity])
  · exact eligible_two _ _ _ _ _
  · exact (norm_add_le_of_le (norm_add_le_of_le (bound hZ x) (edge_bound hZ s h))
    (edge_bound hZ t k)).trans_eq (by ring)

lemma point_blocks (P : Projection γ χ u q B W M) (hZ : Lifts n Z)
    (hc : ∀ x, Congruent γ x (Z x)) (s h : ZMod p) :
    Cubic.Blocks (smallActive γ χ W) M (read P (point P h (edge Z s h))).2 := by
  have hh := point_short P h (edge Z s h)
  have hi : integral (edge Z s h - chars γ h) := by
    convert iadd (edge_int hZ s h) (chars_int (hc h)) using 1
    abel
  exact (point_fit P _ _ hi).blocks (hh.2.1.trans (by norm_num)) (hh.2.2.trans (by norm_num))

#print axioms step_fit
#print axioms targets
#print axioms point_blocks
end Cyclic.Orders.NearFour.Exact.Fast
end
