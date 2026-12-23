import OrdersRectExactFourDefs
import OrdersRectExactFourProjection
import OrdersPeel

/-! Project the bounded representatives onto a common space generated
by actual close differences. On those generators an integral defect of
four representatives is too small to be nonzero. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

variable {H I : Type} {n s : ℕ}

lemma whole_sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by push_cast; rfl⟩

lemma whole_add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by push_cast; rfl⟩

lemma whole_neg {x : ℝ} (hx : Whole x) : Whole (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,by push_cast; rfl⟩

lemma whole_zero {x : ℝ} (hx : Whole x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨a,rfl⟩ := hx
  have ha : |a| < (1:ℤ) := by exact_mod_cast hs
  have hz : a = 0 := by obtain ⟨_,_⟩ := abs_lt.mp ha; omega
  rw [hz,Int.cast_zero]

abbrev Functional (s : ℕ) := Vec s →ₗ[ℝ] ℝ

def cut (n : ℕ) := 4*n+3

def ClosePairs (B : H → Prop) (Y : H → Vec s) (k : ℕ) : Set (Vec s) :=
  {v | ∃ x y, B x ∧ B y ∧ ‖Y x - Y y‖ ≤ eps k ∧ v = Y x - Y y}

def SmallForm (n : ℕ) (w : Functional s) :=
  ∀ y, |w y| ≤ (2:ℝ)^(2*n)*‖y‖

lemma tiny {w : Functional s} (hw : SmallForm n w) {y : Vec s} (hy : ‖y‖ ≤ eps (cut n)) :
    |w y| ≤ 1/8 := by
  have hr := hy.trans (eps_le (by unfold cut; omega : 2*n+3 ≤ cut n))
  refine (hw y).trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_)
  rw [eps,pow_add]
  field_simp
  norm_num

lemma projected_bound (hs : s ≤ n) {w : Functional s} (hw : SmallForm n w)
    {P : Vec s →ₗ[ℝ] Vec s} (hP : ∀ y, ‖P y‖ ≤ (s:ℝ)*‖y‖)
    {x : Vec s} (hx : ‖x‖ ≤ (2:ℝ)^n) :
    |w (P x)| ≤ (2:ℝ)^(cut n) := by
  have hs' : (s:ℝ) ≤ 2^n := by exact_mod_cast hs.trans Nat.lt_two_pow_self.le
  have ht := (hP x).trans (mul_le_mul hs' hx (norm_nonneg _) (by positivity))
  refine (hw _).trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold cut; omega)

lemma projected_zero {S : Set (Vec s)} {P : Vec s →ₗ[ℝ] Vec s}
    (hP : ∀ x, P x ∈ Submodule.span ℝ S)
    {w : Functional s} (h : ∀ y ∈ S, w y = 0) (v : Vec s) : w (P v) = 0 := by
  have hle : Submodule.span ℝ S ≤ w.ker :=
    Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr (h y hy))
  exact LinearMap.mem_ker.mp (hle (hP v))

structure Raw (n : ℕ) (A B : H → Prop) (Y : H → Vec s)
    (P : Finset I) (f : H → H → I → ℝ) (w : H → I → Functional s) : Prop where
  short : ∀ a, A a → ∀ i, SmallForm n (w a i)
  inactive : ∀ a, A a → ∀ i, i ∉ P → w a i = 0
  correct : ∀ a, A a → ∀ i ∈ P, ∀ x y, B x → B y →
    Whole ((f a x i - f a y i) - w a i (Y x - Y y))

variable {A B : H → Prop} {Y : H → Vec s} {P : Finset I}
  {f : H → H → I → ℝ} {w : H → I → Functional s}

lemma Raw.const (h : Raw n A B Y P f w)
    {a b : H} (ha : A a) (hb : A b)
    (he : ∀ x, B x → ∀ i ∈ P, Whole (f a x i - f b x i))
    (i : I) (v : Vec s) (hv : v ∈ ClosePairs B Y (cut n)) : (w a i - w b i) v = 0 := by
  by_cases hi : i ∈ P
  · obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hv
    have hi' := whole_sub (whole_sub (he x hx _ hi) (he y hy _ hi))
      (whole_sub (h.correct a ha i hi x y hx hy) (h.correct b hb i hi x y hx hy))
    rw [LinearMap.sub_apply]
    apply whole_zero
    · convert hi' using 1
      abel
    · exact (abs_sub _ _).trans_lt ((add_le_add (tiny (h.short a ha i) hxy)
        (tiny (h.short b hb i) hxy)).trans_lt (by norm_num))
  rw [h.inactive a ha i hi,h.inactive b hb i hi,sub_self,LinearMap.zero_apply]

variable [AddCommGroup H]

lemma Raw.square (h : Raw n A B Y P f w)
    (hf : ∀ x i, Freiman A (fun a => f a x i))
    {a b c d : H} (ha : A a) (hb : A b) (hc : A c) (hd : A d) (hs : a+b=c+d)
    (i : I) (v : Vec s) (hv : v ∈ ClosePairs B Y (cut n)) :
    (w a i + w b i - (w c i + w d i)) v = 0 := by
  by_cases hi : i ∈ P
  · obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hv
    have hi' := whole_neg (whole_sub
      (whole_add (h.correct a ha i hi x y hx hy) (h.correct b hb i hi x y hx hy))
      (whole_add (h.correct c hc i hi x y hx hy) (h.correct d hd i hi x y hx hy)))
    simp only [LinearMap.sub_apply,LinearMap.add_apply]
    apply whole_zero
    · have hw : f a x i + f b x i = f c x i + f d x i := hf x i _ _ _ _ ha hb hc hd hs
      have hz : f a y i + f b y i = f c y i + f d y i := hf y i _ _ _ _ ha hb hc hd hs
      have he : (f a x i - f a y i) + (f b x i - f b y i) =
          (f c x i - f c y i) + (f d x i - f d y i) := by
        rw [sub_add_sub_comm,hw,hz,sub_add_sub_comm]
      rw [sub_add_sub_comm,sub_add_sub_comm (f c x i - f c y i),he,
        sub_sub_sub_cancel_left,neg_sub] at hi'
      exact hi'
    · have u := (abs_add_le _ _).trans (add_le_add (tiny (h.short a ha i) hxy)
        (tiny (h.short b hb i) hxy))
      have z := (abs_add_le _ _).trans (add_le_add (tiny (h.short c hc i) hxy)
        (tiny (h.short d hd i) hxy))
      exact (abs_sub _ _).trans_lt ((add_le_add u z).trans_lt (by norm_num))
  simp only [h.inactive a ha i hi,h.inactive b hb i hi,h.inactive c hc i hi,h.inactive d hd i hi,
    add_zero,sub_zero,LinearMap.zero_apply]

structure Cut (n : ℕ) (A B : H → Prop) (Y : H → Vec s)
    (P : Finset I) (f : H → H → I → ℝ) (c : H → I → Functional s) : Prop where
  free : Freiman A c
  bound : ∀ a, A a → ∀ x i, |c a i (Y x)| ≤ (2:ℝ)^n
  correct : ∀ a, A a → ∀ i ∈ P, ∀ x y, B x → B y → ‖Y x - Y y‖ ≤ eps n →
    Whole ((f a x i - f a y i) - (c a i (Y x) - c a i (Y y)))
  same : ∀ a b, A a → A b → (∀ x, B x → ∀ i ∈ P, Whole (f a x i - f b x i)) →
    c a = c b

theorem Raw.reduce (h : Raw n A B Y P f w)
    (hf : ∀ x i, Freiman A (fun a => f a x i)) (hs : s ≤ n)
    (hy : ∀ x, ‖Y x‖ ≤ (2:ℝ)^n) :
    ∃ c, Cut (cut n) A B Y P f c := by
  obtain ⟨π,hπ,hm,hb⟩ := projection (ClosePairs B Y (cut n))
  refine ⟨fun a i => (w a i).comp π,⟨?_,?_,?_,?_⟩⟩
  · intro a b c d ha hb hc hd he
    funext i
    apply LinearMap.ext
    intro v
    have hx := projected_zero hm (h.square hf ha hb hc hd he i) v
    exact sub_eq_zero.mp hx
  · exact fun a ha x i => projected_bound hs (h.short a ha i) hb (hy x)
  · intro a ha i hi x y hx hy hxy
    have he : π (Y x-Y y) = Y x-Y y := hπ _ ⟨x,y,hx,hy,hxy,rfl⟩
    simp only [LinearMap.comp_apply,← map_sub,he]
    exact h.correct a ha i hi x y hx hy
  · intro a b ha hb he
    funext i
    apply LinearMap.ext
    intro v
    exact sub_eq_zero.mp (projected_zero hm (h.const ha hb he i) v)

#print axioms Raw.square
#print axioms Raw.reduce
end Cyclic.Orders.NearFour.Exact.Axis
end
