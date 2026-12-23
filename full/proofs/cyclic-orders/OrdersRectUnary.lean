import OrdersRectData
import OrdersRectFreeze

/-! At fixed total the replacement terms are unary. A single mixed
equation holds on the original joint space of functions of the free
variable, including the case of an empty tail. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Ordered Sharp
set_option autoImplicit false

variable {H U Z V : Type} [AddCommGroup H] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] {m r n d l : ℕ}
  {L : V →ₗ[ℚ] V} {u : H} {s : Samples H} {M : H → U →ₗ[ℚ] V}

def swapAt (u w a : H) : Tri H := (a,w,u-a-w)

lemma unary_error {P : Tri H → Prop} {R : H → U →ₗ[ℚ] V} {W : H → Submodule ℚ V}
    {J : Tri H → U →ₗ[ℚ] V} {C A B : H → U →ₗ[ℚ] Z}
    {o : Tri H ≃ Tri H} {q : Samples H → Pair H}
    (ha : aligned P M R W J C A B) {x : Box H}
    (ht : corners P (o x.1) (q x.2))
    (htot : (o x.1).1+(o x.1).2.1+(o x.1).2.2 = u)
    (hL : W u ≤ L.ker)
    (hL' : W ((q x.2).1+(o x.1).2.1+(o x.1).2.2) ≤ L.ker)
    {F : H → Row r H U} (hf : (axis o q C A B).Holds V l F x) :
    D r l (fun z y => L (J (o x.1) (F y z)) -
      L (J (swapAt u (q x.2).2 (o x.1).1) (F y z))) := by
  have h := partner_error (o := o) (q := q) (x := x) ha ht (by rw [htot]; exact hL) hL' hf
  have hh : partner (o x.1) (q x.2).2 = swapAt u (q x.2).2 (o x.1).1 := by
    unfold partner swapAt
    rw [← htot]
    congr 2
    abel
  simpa only [delta,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,hh] using h

variable [Fintype H] {T : Tab m r H U} {A : H → Prop}
  (g : Drop.Controls Z n d T A M)

def j₁ (u : H) (s : Samples H) (a : H) := g.J1 (swapAt u s.1.2 a)
def j₂ (u : H) (s : Samples H) (b : H) := g.J2 (rot.symm (swapAt u s.2.1.2 b))
def j₃ (u : H) (s : Samples H) (c : H) := g.J3 (rot (swapAt u s.2.2.2 c))

def active (u : H) (s : Samples H) (a : H) := A a ∧ g.P (swapAt u s.1.2 a)

def N₁ (L : V →ₗ[ℚ] V) (u : H) (s : Samples H) (a : H) := L.comp (M a - j₁ g u s a)
def N₂ (L : V →ₗ[ℚ] V) (u : H) (s : Samples H) (b : H) := L.comp (M b - j₂ g u s b - g.ref u)
def N₃ (L : V →ₗ[ℚ] V) (u : H) (s : Samples H) (c : H) := L.comp (M c - j₃ g u s c)

lemma mixed {a b : H} {F : H → Row r H U}
    (ht : allCorners g.P (fixBox u s a b))
    (hf : (tests g).hit V l F (fixBox u s a b))
    (hL : g.W u ≤ L.ker) (h₁ : g.W (u+s.1.1) ≤ L.ker)
    (h₂ : g.W (u+s.2.1.1) ≤ L.ker) (h₃ : g.W (u+s.2.2.1) ≤ L.ker) :
    active g u s a ∧ D r (l+l+l) (fun z y =>
      (N₁ g L u s a + N₂ g L u s b + N₃ g L u s (u-a-b)) (F y z)) := by
  let c := u-a-b
  let x := fixBox u s a b
  have ht₁ : a+b+c = u := by unfold c; abel
  have ht₂ : b+c+a = u := by unfold c; abel
  have ht₃ : c+a+b = u := by unfold c; abel
  have hp : g.P (a,b,c) := ht.1.1
  refine ⟨⟨(g.mem _ _ _ hp).1,?_⟩,?_⟩
  · have he : b+c = u-a := by unfold c; abel
    rw [swapAt,← he]
    exact ht.1.2.1
  have e₁ : D r l (fun z y => L (g.J1 (a,b,c) (F y z)) - L (j₁ g u s a (F y z))) := by
    refine unary_error (x := x) (o := Equiv.refl _) (q := Prod.fst) (first_aligned g)
      ht.1 ht₁ hL ?_ hf.1
    change g.W (a+s.1.1+b+c) ≤ L.ker
    rwa [show a+s.1.1+b+c = u+s.1.1 by rw [← ht₁]; abel]
  have e₂ : D r l (fun z y => L (g.J2 (a,b,c) (F y z)) - L (j₂ g u s b (F y z))) := by
    refine unary_error (x := x) (o := rot) (q := fun v => v.2.1) (second_aligned g)
      ht.2.1 ht₂ hL ?_ hf.2.1
    change g.W (b+s.2.1.1+c+a) ≤ L.ker
    rwa [show b+s.2.1.1+c+a = u+s.2.1.1 by rw [← ht₂]; abel]
  have e₃ : D r l (fun z y => L (g.J3 (a,b,c) (F y z)) - L (j₃ g u s c (F y z))) := by
    refine unary_error (x := x) (o := rot.symm) (q := fun v => v.2.2) (third_aligned g)
      ht.2.2 ht₃ hL ?_ hf.2.2
    change g.W (c+s.2.2.1+a+b) ≤ L.ker
    rwa [show c+s.2.2.1+a+b = u+s.2.2.1 by rw [← ht₃]; abel]
  have h := (e₁.add e₂).add e₃
  refine Eq.mp (congrArg (D r (l+l+l)) ?_) h
  funext z y
  have e := equation g hp (F y z) L (by rw [ht₁]; exact hL)
  rw [ht₁] at e
  change L (g.J1 (a,b,c) (F y z)) - L (j₁ g u s a (F y z)) +
    (L (g.J2 (a,b,c) (F y z)) - L (j₂ g u s b (F y z))) +
    (L (g.J3 (a,b,c) (F y z)) - L (j₃ g u s c (F y z))) =
    (N₁ g L u s a + N₂ g L u s b + N₃ g L u s c) (F y z)
  simp only [N₁,N₂,N₃,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,map_sub]
  rw [show L (M b (F y z)) - L (j₂ g u s b (F y z)) - L (g.ref u (F y z)) =
      L (M b (F y z)) - L (j₂ g u s b (F y z)) +
       ((L (g.J1 (a,b,c) (F y z)) + L (g.J2 (a,b,c) (F y z)) + L (g.J3 (a,b,c) (F y z))) -
        (L (M a (F y z)) + L (M b (F y z)) + L (M c (F y z)))) by rw [e]; abel]
  abel

lemma restore_first {a : H} (ha : active g u s a) (L : V →ₗ[ℚ] V)
    {G : Tab m r H U} (he : E m r l (T-G)) :
    E m r (n+l) (fun p x z => L (M a (T p x z)) - N₁ g L u s a (G p x z)) := by
  have hk : (g.C1 a).ker ≤ (j₁ g u s a).ker := g.ker1 a s.1.2 (u-a-s.1.2) ha.2
  obtain ⟨J,hJ⟩ := factor hk
  have h := ((g.cheap1 a).map (L.comp J)).add (he.map (N₁ g L u s a))
  refine Eq.mp (congrArg (E m r (n+l)) ?_) h
  funext p x z
  simp only [N₁,LinearMap.comp_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,map_sub,hJ]
  abel

#print axioms mixed
#print axioms restore_first
end Cyclic.Orders.Rect
end
