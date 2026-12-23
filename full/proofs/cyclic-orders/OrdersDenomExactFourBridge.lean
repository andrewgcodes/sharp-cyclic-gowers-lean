import OrdersDenomExactFourCompose
import OrdersRectExactFour

/-! The two directional tests, one common change of coordinates, and
the final real linear solve. The original scalar table is retained on
the restricted set throughout. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

theorem resolve_of_pre (hpre : PreResolve) : Resolve := by
  intro A hA
  obtain ⟨B,hB,first⟩ := hpre A hA
  obtain ⟨C,hC,second⟩ := rechart (A+B) (by omega)
  refine ⟨B+C,by omega,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := first t ht
  obtain ⟨R',hR'⟩ := second t ht
  refine ⟨max R R',?_⟩
  intro p _ hp r s d D Z Y Q f h
  obtain ⟨S,hS,hρ,r₁,s₁,Z₁,Y₁,hZ₁,hY₁,hπ,hσ,hready⟩ :=
    hR ((le_max_left _ _).trans hp) D Z Y Q f h
  have h₁ : B*t^8 ≤ (A+B)*t^8 := Nat.mul_le_mul_right _ (by omega)
  have h₂ : A*t^9 ≤ (A+B)*t^9 := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨r₂,s₂,Z₂,Y₂,hZ₂,hY₂,hπ',hσ',hres⟩ :=
    hR' ((le_max_right _ _).trans hp) S Z₁ Y₁ f (h.size.trans h₂) ((eps_le h₁).trans hρ)
      (hZ₁.mono h₁) (hY₁.mono h₁)
      (fun a x hx i => (h.bound a x (hS _ hx) i).trans (pow_le_pow_right₀ (by norm_num) h₂))
      (hready.enlarge (by omega))
  have h₃ : C*t^8 ≤ (B+C)*t^8 := Nat.mul_le_mul_right _ (by omega)
  exact ⟨S,hS,(eps_le (Nat.mul_le_mul_right _ (by omega : B ≤ B+C))).trans hρ,
    r₂,s₂,Z₂,Y₂,hZ₂.mono h₃,hY₂.mono h₃,hπ.trans hπ',hσ.trans hσ',
    hres.enlarge (by omega)⟩

lemma Component.enlarge {p r s A B t : ℕ} {D : ZMod p × ZMod p → Prop}
    {q : ZMod p → ZMod p → ℝ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    (h : Component A t D q Z Y) (hab : A ≤ B) : Component B t D q Z Y := by
  obtain ⟨d,e,U,W,P,Q,hd,he,hr⟩ := h
  have h₁ : A*t^8 ≤ B*t^8 := Nat.mul_le_mul_right _ hab
  refine ⟨d,e,U,W,P,Q,hd.trans h₁,he.trans (Nat.mul_le_mul_right _ hab),?_⟩
  intro a x hx
  obtain ⟨v,w,hv,hc,hw,heq⟩ := hr a x hx
  exact ⟨v,w,fun i => (hv i).trans (pow_le_pow_right₀ (by norm_num) h₁),hc,
    fun i => (hw i).trans (Nat.pow_le_pow_right (by decide) h₁),heq⟩

theorem refine_of_resolve (hresolve : Resolve) : Refine := by
  intro A hA
  obtain ⟨B,hB,hnorm⟩ := normalize A hA
  obtain ⟨C,hC,hres⟩ := hresolve B hB
  obtain ⟨F,hF,hfin⟩ := finish (B+C) (by omega)
  let L := B+C+F
  refine ⟨L,by unfold L;omega,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := hres t ht
  refine ⟨R,?_⟩
  intro p _ hp D q hρ hq r s d Z Y U P Q hZ hY hd he
  obtain ⟨D₁,h₁,m,V,J,f,h,old⟩ := hnorm t ht D q hρ hq Z Y U P Q hZ hY hd he
  obtain ⟨S,hS,hden,r',s',Z',Y',hz,hy,hπ,hσ,hready⟩ := hR hp D₁ Z Y J f h
  have hold := old.pull hS hπ hσ
  obtain ⟨π,ha⟩ := hπ
  obtain ⟨σ,hx⟩ := hσ
  let J' (i) := Axis.pull (J i) π σ
  have hcong (a x) (hax : S (a,x)) (i) :
      ∃ z : ℤ, f a x i - (J' i).eval (Z' a) (Y' x) = z := by
    rw [show (J' i).eval (Z' a) (Y' x) = (J i).eval (Z a) (Y x) by
      unfold J'
      rw [Axis.eval_pull,ha,hx]]
    exact h.congr a x (hS _ hax) i
  have h₂ : B*t^9 ≤ (B+C)*t^9 := Nat.mul_le_mul_right _ (by omega)
  have hnew : Component F t S (fun a x => ∑ i, V i * f a x i) Z' Y' :=
    hfin t ht S Z' Y' J' f (h.size.trans h₂)
      (fun a x hh i => (h.bound a x (hS _ hh) i).trans (pow_le_pow_right₀ (by norm_num) h₂))
      hcong (hready.enlarge (by omega)) V
  have hall : Component L t S q Z' Y' := by
    simpa only [sub_add_cancel] using
      (hold.plus hnew).enlarge (by unfold L;omega : B+F ≤ L)
  obtain ⟨d',e',U',W',P',Q',hd',he',hfit⟩ := hall
  have h₃ : C*t^8 ≤ L*t^8 := Nat.mul_le_mul_right _ (by unfold L;omega)
  exact ⟨S,fun u hu => h₁ _ (hS u hu),(eps_le h₃).trans hden,
    r',s',d',e',Z',Y',U',W',P',Q',hz.mono h₃,hy.mono h₃,hd',he',hfit⟩

theorem refine_of_halving (hh : Halving) : Refine :=
  refine_of_resolve (resolve_of_pre (pre_resolve_of_halving hh))

#print axioms resolve_of_pre
#print axioms refine_of_halving
end Cyclic.Orders.NearFour.Exact
end
