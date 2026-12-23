import OrdersReplicasShift

/-! Unary partitions enforce the needed identities for
all shifted words. Their sizes depend on the scale alone. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


open Three (Enforce)
def live (F : Family n W e f) (p : I → H → Idx (Wide.tags n)) (a h : I) (i : Formal H) :=
    i.Valid (F.label a h) ∧ i.Valid (p (a+h))

lemma marked (hn : 1 ≤ n) (a : I) :
    Enforce (90045*n) (fun i => i.Valid (D.tag a)) :=
  Three.encode (Stack.marks hn) (D.tag a) _ fun _ h => h

lemma refs (hn : 1 ≤ n) (a h : I) : Enforce (180091*n) (Ref D a h) :=
  ((marked D hn a).and ((marked D hn (a+h)).and (Three.labels (F.label a h)))).mono (by omega)

omit [Fintype H] [Fintype I] in
lemma admissible_tags (F : Family n W e f) (x : Trio I) :
    Enforce (2*n) (admissible F x) :=
  ((Three.labels (F.label x.1 x.2.1)).and
    (Three.labels (F.label (x.1+x.2.1) x.2.2))).mono (by omega)

lemma shared (hn : 1 ≤ n) (x : Trio I) (s : I × I) :
    Enforce (540277*n) (Shared D x s) :=
  ((refs D hn x.1 s.1).and ((refs D hn x.2.1 s.2).and
    ((refs D hn x.2.2 (-(s.1+s.2))).and
      ((admissible_tags F x).and (admissible_tags F (move x s)))))).mono (by omega)

def tagBits (n : ℕ) := 5200000*n

theorem make_tag (hn : 1 ≤ n) (p : I → H → Idx (Wide.tags n)) (x : Trio I)
    (s : Fin 9 → I × I) (r : I × I → I) :
    ∃ t : I → H → Idx (tagBits n), ∀ a (w : Formal H), w.Valid (t a) →
      w.Valid (D.tag a) ∧ ∀ i, live F p a (r (s i)) w ∧ Shared D x (s i) w := by
  have h (a : I) : Enforce (tagBits n) (fun w =>
      w.Valid (D.tag a) ∧ ∀ i, live F p a (r (s i)) w ∧ Shared D x (s i) w) := by
    have h₀ (i : Fin 9) : Enforce (560000*n)
        (fun w => live F p a (r (s i)) w ∧ Shared D x (s i) w) :=
      (((Three.labels (F.label a (r (s i)))).and (Three.labels (p (a+r (s i))))).and
        (shared D hn x (s i))).mono (by unfold Wide.tags;omega)
    exact ((marked D hn a).and (Three.together h₀)).mono (by unfold tagBits;omega)
  unfold Enforce at h
  choose t ht using h
  exact ⟨t,ht⟩

#print axioms make_tag
end Cyclic.Orders.Joint.Replicas
end
