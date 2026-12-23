import OrdersDenomExactFourNormalize
import OrdersBracketExactFour

/-! Pullbacks of old gates by the linear restrictions of the enlarged
visible tuples, and exact sums of the two fractional and integer lists. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r s r' s' r'' s'' d e j l n m t A B : ℕ}
  {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'} {Z'' : ZMod p → Vec r''}
  {D S : ZMod p × ZMod p → Prop} {q g : ZMod p → ZMod p → ℝ}

lemma Extends.trans (ha : Extends Z Z') (hb : Extends Z' Z'') : Extends Z Z'' := by
  obtain ⟨π,hπ⟩ := ha
  obtain ⟨ρ,hρ⟩ := hb
  exact ⟨π.comp ρ,fun x => by rw [LinearMap.comp_apply,hρ,hπ]⟩

lemma Ready.enlarge {f : ZMod p → ZMod p → Vec d} (h : Ready A t D Z Y f)
    (hab : A ≤ B) : Ready B t D Z Y f := by
  obtain ⟨T,hc,hw,he⟩ := h
  refine ⟨T,hc.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab))),hw,?_⟩
  intro v hv
  obtain ⟨P,Q,hl,hr⟩ := he v hv
  have hs : eps (B*t^9) ≤ eps (A*t^9) := eps_le (Nat.mul_le_mul_right _ hab)
  refine ⟨P,Q,⟨?_,?_⟩,fun a x hx => ⟨(hr a x hx).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hab)),(hr a x hx).2⟩⟩
  · exact fun a b x ha hb hx hh => hl.1 a b x ha hb hx (hh.trans hs)
  exact fun a x y ha hx hy hh => hl.2 a x y ha hx hy (hh.trans hs)

lemma Resolved.enlarge {f : ZMod p → ZMod p → Vec d} (h : Resolved A t D Z Y f)
    (hab : A ≤ B) : Resolved B t D Z Y f := by
  obtain ⟨a,T,hp,hq,hc,hw,he⟩ := h
  refine ⟨a,T,hp,hq.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab)),
    hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ hab))),hw,?_⟩
  intro v hv
  obtain ⟨P,hP⟩ := he v hv
  refine ⟨P,?_⟩
  intro a x hx
  obtain ⟨z,hz,h⟩ := hP a x hx
  exact ⟨z,hz.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab)),h⟩

lemma Component.pull (h : Component A t D q Z Y) (hS : ∀ u, S u → D u)
    (hz : Extends Z Z') (hy : Extends Y Y') : Component A t S q Z' Y' := by
  obtain ⟨π,hπ⟩ := hz
  obtain ⟨ρ,hρ⟩ := hy
  obtain ⟨d,e,U,W,P,Q,hd,he,h⟩ := h
  refine ⟨d,e,U,W,Axis.pull P π ρ,fun i => Axis.pull (Q i) π ρ,hd,he,?_⟩
  intro a x hx
  simpa only [Axis.eval_pull,hπ,hρ] using h a x (hS _ hx)

lemma Component.plus (hq : Component A t D q Z Y) (hg : Component B t D g Z Y) :
    Component (A+B) t D (fun a x => q a x + g a x) Z Y := by
  obtain ⟨d,e,U,W,P,Q,hd,he,hq⟩ := hq
  obtain ⟨j,l,V,X,R,T,hj,hl,hg⟩ := hg
  have hA : A*t^8 ≤ (A+B)*t^8 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hB : B*t^8 ≤ (A+B)*t^8 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  refine ⟨d+j,e+l,Fin.append U V,Fin.append W X,Rechart.addScaled P R 1,Fin.append Q T,
    by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega,?_⟩
  intro a x hx
  obtain ⟨v,w,hv,hc,hw,h₁⟩ := hq a x hx
  obtain ⟨v',w',hv',hc',hw',h₂⟩ := hg a x hx
  refine ⟨Fin.append v v',Fin.append w w',?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hv i).trans (pow_le_pow_right₀ (by norm_num) hA)
    | right i =>
      rw [Fin.append_right]
      exact (hv' i).trans (pow_le_pow_right₀ (by norm_num) hB)
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hc i
    | right i => simpa only [Fin.append_right] using hc' i
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hw i).trans (Nat.pow_le_pow_right (by decide) hA)
    | right i =>
      rw [Fin.append_right]
      exact (hw' i).trans (Nat.pow_le_pow_right (by decide) hB)
  simp only [Rechart.eval_addScaled,one_mul,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    h₁,h₂]
  abel

#print axioms Component.plus
end Cyclic.Orders.NearFour.Exact
end
