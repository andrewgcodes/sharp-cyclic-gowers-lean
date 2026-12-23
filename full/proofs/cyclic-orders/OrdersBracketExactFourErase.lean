import OrdersBracketExactFourProjection

/-! Remove both short parts of a separately affine form. The mixed
term uses both common multipliers, once each, and needs the local
hypothesis on the Cartesian product of the two projections. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable {r' s' : ℕ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'} {S : ZMod p × ZMod p → Prop}

def Integral (x : ℝ) := ∃ z : ℤ, x = z
namespace Integral
variable {x y : ℝ}

theorem zero : Integral 0 := ⟨0,by simp⟩

lemma add (h : Integral x) (g : Integral y) : Integral (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,(Int.cast_add _ _).symm⟩

lemma sub (h : Integral x) (g : Integral y) : Integral (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,(Int.cast_sub _ _).symm⟩

lemma mul (h : Integral x) (g : Integral y) : Integral (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,(Int.cast_mul _ _).symm⟩

lemma zsmul (c : ℤ) (h : Integral x) : Integral (c • x) := by
  rw [zsmul_eq_mul]
  exact mul ⟨c,rfl⟩ h

lemma nsmul (c : ℕ) (h : Integral x) : Integral ((c:ℝ)*x) :=
  mul ⟨c,(Int.cast_natCast c).symm⟩ h

lemma sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Integral (f i)) :
    Integral (∑ i, f i) := by
  unfold Integral at h
  choose z hz using h
  exact ⟨∑ i, z i,by simp only [hz,Int.cast_sum]⟩

theorem span {D : ZMod p → Prop} (L : Vec r →ₗ[ℝ] ℝ)
    (h : ∀ a a', D a → D a' → ‖Z a-Z a'‖ ≤ eps m → Integral (L (Z a-Z a')))
    {x : Vec r} (hx : x ∈ localSpan D Z m) : Integral (L x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,a',ha,ha',hb,rfl⟩ := hx
    exact h _ _ ha ha' hb
  | zero => rw [map_zero]; exact zero
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | smul c _ _ h => rw [map_zsmul]; exact zsmul c h

end Integral

abbrev rows (S : ZMod p × ZMod p → Prop) (a : ZMod p) := ∃ x, S (a,x)
abbrev cols (S : ZMod p × ZMod p → Prop) (x : ZMod p) := ∃ a, S (a,x)

variable {F : BiAffine r s}

lemma left_scope (hf : LocalIntegral m S Z Y F) {y : ZMod p} (hy : cols S y)
    {u : Vec r} (hu : u ∈ localSpan (rows S) Z m) :
    Integral (F.left u + F.bil u (Y y)) := by
  apply Integral.span (F.left + F.bil.flip (Y y)) _ hu
  intro a a' ha ha' hb
  have h : Integral (F.eval (Z a) (Y y) - F.eval (Z a') (Y y)) := hf.1 _ _ y ha ha' hy hb
  convert h using 1
  change F.left _ + F.bil _ _ = _
  rw [map_sub,map_sub,LinearMap.sub_apply,BiAffine.eval,BiAffine.eval]
  ring

lemma right_scope (hf : LocalIntegral m S Z Y F) {a : ZMod p} (ha : rows S a)
    {v : Vec s} (hv : v ∈ localSpan (cols S) Y m) :
    Integral (F.right v + F.bil (Z a) v) := by
  apply Integral.span (F.right + F.bil (Z a)) _ hv
  intro x x' hx hx' hb
  have h : Integral (F.eval (Z a) (Y x) - F.eval (Z a) (Y x')) := hf.2 a _ _ ha hx hx' hb
  convert h using 1
  change F.right _ + F.bil _ _ = _
  rw [map_sub,map_sub,BiAffine.eval,BiAffine.eval]
  ring

lemma mixed_scope (hf : LocalIntegral m S Z Y F)
    {u : Vec r} (hu : u ∈ localSpan (rows S) Z m)
    {v : Vec s} (hv : v ∈ localSpan (cols S) Y m) :
    Integral (F.bil u v) := by
  apply Integral.span (F.bil u) _ hv
  intro y y' hy hy' _
  simpa only [map_sub,add_sub_add_left_eq_sub] using
    (left_scope hf hy hu).sub (left_scope hf hy' hu)

theorem remove (hf : LocalIntegral m S Z Y F) {a x : ZMod p}
    (ha : rows S a) (hx : cols S x) {u : Vec r} {v : Vec s} {q q' : ℕ}
    (hu : q • (Z a - u) ∈ localSpan (rows S) Z m)
    (hv : q' • (Y x - v) ∈ localSpan (cols S) Y m) :
    Integral (((q*q':ℕ):ℝ) * (F.eval (Z a) (Y x) - F.eval u v)) := by
  have h₁ := (left_scope hf hx hu).nsmul q'
  have h₂ := (right_scope hf ha hv).nsmul q
  have h₃ := mixed_scope hf hu hv
  convert (h₁.add h₂).sub h₃ using 1
  simp only [BiAffine.eval,Nat.cast_mul,map_nsmul,map_sub,LinearMap.smul_apply,
    LinearMap.sub_apply]
  simp only [nsmul_eq_mul]
  ring

#print axioms remove
end Rechart
end Cyclic.Orders.NearFour.Exact
end
