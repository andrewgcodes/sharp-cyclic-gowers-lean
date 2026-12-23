import OrdersDropCompare
import OrdersOrderedBasic

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V Z : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z] {m r n t l s : ℕ}

def readout (T : Tab m r H U) (f : U →ₗ[ℚ] V) : Tab m r H V :=
  fun p x z => f (T p x z)

structure Data (n t : ℕ) (T : Tab m r H U) (A : H → Prop) (M : H → U →ₗ[ℚ] V) where
  F : H → Tab m r H V
  P : Ordered.Idx n → Tab m r H V
  k : H → H → Ordered.Idx n
  err : ∀ a b, E m r n (F a + F b - F (a+b) - P (k a b))
  fit : ∀ a, A a → E m r t (F a - readout T (M a))

def sumMap (M : H → U →ₗ[ℚ] V) (w : Trio H) := M w.1 + M w.2.1 + M w.2.2

def diff (M : H → U →ₗ[ℚ] V) (h a : H) := M a - M (a+h)

variable {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V}

lemma dataOf (F : Tab (m+1) r H V) (hF : B (m+1) r n F) (L : V →ₗ[ℚ] V)
    (hf : ∀ a, A a → E m r t (fun p x z => L (F (Fin.cons a p) x z) - M a (T p x z))) :
    Nonempty (Data n t T A M) := by
  obtain ⟨_,P,_,he⟩ := B_succ.mp hF
  choose k hk using he
  refine ⟨⟨fun a => readout (Ordered.slice F a) L, fun i => readout (P i) L, k,
    fun a b => ?_, hf⟩⟩
  convert (hk a b).map L using 1
  funext p x z
  simp [readout]

namespace Data
variable (d : Data n t T A M)

def color (w : Trio H) := (d.k w.1 w.2.1, d.k (w.1+w.2.1) w.2.2)

def tag (j : H × H) (w : Trio H) :=
  (d.k w.1 j.1,d.k w.2.1 j.2,d.k w.2.2 (-(j.1+j.2)))

def good (i : Ordered.Idx n × Ordered.Idx n) (w : Trio H) : Prop :=
  (A w.1 ∧ A w.2.1 ∧ A w.2.2) ∧ d.color w = i

lemma sumError {i : Ordered.Idx n × Ordered.Idx n} {w : Trio H} (hw : d.good i w) :
    E m r (2*n+3*t) (readout T (sumMap M w) - d.F (total w) - d.P i.1 - d.P i.2) := by
  rcases w with ⟨a,b,c⟩
  obtain ⟨⟨ha,hb,hc⟩,rfl⟩ := hw
  have he := ((d.err a b).add (d.err (a+b) c)).sub
    (((d.fit a ha).add (d.fit b hb)).add (d.fit c hc))
  convert he.mono (show n+n+(t+t+t) ≤ 2*n+3*t by omega) using 1
  funext p x z
  simp only [sumMap,total,color,readout,Pi.sub_apply,Pi.add_apply,LinearMap.add_apply]
  abel

lemma compareError {i : Ordered.Idx n × Ordered.Idx n} {w w' : Trio H}
    (hw : d.good i w) (hw' : d.good i w') (hu : total w' = total w) :
    E m r (4*n+6*t) (readout T (sumMap M w - sumMap M w')) := by
  have he := (d.sumError hw).sub (d.sumError hw')
  convert he.mono (show 2*n+3*t+(2*n+3*t) ≤ 4*n+6*t by omega) using 1
  funext p x z
  simp only [readout,hu,Pi.sub_apply,LinearMap.sub_apply]
  abel

lemma diffError {a h : H} (ha : A a) (hh : A (a+h)) :
    E m r (n+2*t) (readout T (diff M h a) + d.F h - d.P (d.k a h)) := by
  have he := ((d.err a h).sub (d.fit a ha)).add (d.fit (a+h) hh)
  convert he.mono (show n+t+t ≤ n+2*t by omega) using 1
  funext p x z
  simp only [diff,readout,Pi.sub_apply,Pi.add_apply,LinearMap.sub_apply]
  abel

lemma compareDiff {a a' h : H} (ha : A a) (hh : A (a+h)) (ha' : A a') (hh' : A (a'+h))
    (hk : d.k a h = d.k a' h) :
    E m r (2*n+4*t) (readout T (diff M h a - diff M h a')) := by
  have he := (d.diffError ha hh).sub (d.diffError ha' hh')
  convert he.mono (show n+2*t+(n+2*t) ≤ 2*n+4*t by omega) using 1
  funext p x z
  simp only [readout,hk,Pi.sub_apply,Pi.add_apply,LinearMap.sub_apply]
  abel

end Data

omit [AddCommGroup H] in
lemma clean (Q : Trio H → Prop) (a : Trio H → H) (f : H → U →ₗ[ℚ] V)
    (hf : ∀ w, Q w → E m r l (readout T (f (a w)))) :
    ∃ g : H → U →ₗ[ℚ] V, (∀ x, E m r l (readout T (g x))) ∧ ∀ w, Q w → g (a w) = f (a w) := by
  refine ⟨fun x => if E m r l (readout T (f x)) then f x else 0,fun x => ?_,fun w hw => if_pos (hf w hw)⟩
  dsimp only
  split
  · assumption
  · exact E.zero

lemma Data.unary (d : Data n t T A M) (i : Ordered.Idx n × Ordered.Idx n)
    (Q : Trio H → Prop) (w₀ : Trio H) (hw₀ : Q w₀) (j : H × H)
    (hQ : ∀ w, Q w → d.good i w ∧ d.good i (move w j) ∧ d.tag j w = d.tag j w₀) :
    ∃ f g h : H → U →ₗ[ℚ] V, (∀ a, E m r (6*n+10*t) (readout T (f a))) ∧
      (∀ b, E m r (6*n+10*t) (readout T (g b))) ∧
      (∀ c, E m r (6*n+10*t) (readout T (h c))) ∧
      ∀ w, Q w → sumMap M w - sumMap M (move w j) = f w.1 + g w.2.1 + h w.2.2 := by
  obtain ⟨hw,hw',_⟩ := hQ w₀ hw₀
  let S := sumMap M w₀ - sumMap M (move w₀ j)
  have hS : E m r (4*n+6*t) (readout T S) := d.compareError hw hw' (move_total _ _)
  let f := fun a => diff M j.1 a - diff M j.1 w₀.1 + S
  let g := fun b => diff M j.2 b - diff M j.2 w₀.2.1
  let h := fun c => diff M (-(j.1+j.2)) c - diff M (-(j.1+j.2)) w₀.2.2
  have hf (w) (hq : Q w) : E m r (6*n+10*t) (readout T (f w.1)) := by
    obtain ⟨hp,hp',ht⟩ := hQ w hq
    exact ((d.compareDiff (h:=j.1) hp.1.1 hp'.1.1 hw.1.1 hw'.1.1 (congrArg Prod.fst ht)).add hS).mono
      (by omega)
  have hg (w) (hq : Q w) : E m r (6*n+10*t) (readout T (g w.2.1)) := by
    obtain ⟨hp,hp',ht⟩ := hQ w hq
    exact (d.compareDiff (h:=j.2) hp.1.2.1 hp'.1.2.1 hw.1.2.1 hw'.1.2.1
      (congrArg (fun u => u.2.1) ht)).mono (by omega)
  have hh (w) (hq : Q w) : E m r (6*n+10*t) (readout T (h w.2.2)) := by
    obtain ⟨hp,hp',ht⟩ := hQ w hq
    exact (d.compareDiff (h:=-(j.1+j.2)) hp.1.2.2 hp'.1.2.2 hw.1.2.2 hw'.1.2.2
      (congrArg (fun u => u.2.2) ht)).mono (by omega)
  obtain ⟨f',hf',ef⟩ := clean Q Prod.fst f hf
  obtain ⟨g',hg',eg⟩ := clean Q (fun w => w.2.1) g hg
  obtain ⟨h',hh',eh⟩ := clean Q (fun w => w.2.2) h hh
  refine ⟨f',g',h',hf',hg',hh',fun w hw => ?_⟩
  rw [ef w hw,eg w hw,eh w hw]
  simp only [f,g,h,S,sumMap,move,diff]
  abel

end Cyclic.Orders.Drop
end
