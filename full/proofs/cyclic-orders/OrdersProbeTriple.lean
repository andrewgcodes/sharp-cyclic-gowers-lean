import OrdersProbePair

/-! Two distinct references in each slot with all twenty-seven
incidences and simultaneous image tests. Each axis can have its
own set of possible clocks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [NeZero p] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Cyclic.Orders.Joint.Response (Point first second third)

def Valid (S : Finset (ZMod p →+ Space U W)) (D : ℝ) (n : ℕ) (z : ZMod p) :=
  z ≠ 0 ∧ ∀ P ∈ S, Detects U W D n P z

lemma rare (S : Finset (ZMod p →+ Space U W)) (hs : S.card ≤ 2^l)
    (hp : 2^(n+1) ≤ p) :
    pr (fun z => ¬Valid S D (l+(n+1)) z) ≤ eps n := by
  have hz : pr (fun z : ZMod p => z=0) ≤ eps (n+1) := by
    have he : (1:ℝ)/(p:ℝ) ≤ 1/(2:ℝ)^(n+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp)
    rw [Cube.pr_num,Counting.num_sum,Counting.size,ZMod.card,eps]
    rw [sum_eq_single (0 : ZMod p)]
    · rw [if_pos (show (0:ZMod p) = 0 from rfl)]; exact he
    · exact fun x _ h => if_neg h
    simp
  let F := fun z => ∀ P ∈ S, Detects U W D (l+(n+1)) P z
  have hf : pr (fun z => ¬F z) ≤ eps (n+1) := simultaneous S hs
  refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
    ((add_le_add hz hf).trans ?_))
  · intro z h
    exact or_iff_not_imp_left.mpr (fun hne hh => h ⟨hne,hh⟩)
  rw [Ordered.eps_add',show eps 1=1/2 by norm_num [eps]]
  linarith

def loss (n : ℕ) := n*4+1

def allCorners (E : Point (ZMod p) → Prop) (u v : Point (ZMod p)) :=
  double (double (double E (first _) u.1 v.1) (second _) u.2.1 v.2.1)
    (third _) u.2.2 v.2.2

theorem triple (E : Point (ZMod p) → Prop) (he : eps n ≤ pr E)
    (S : Fin 3 → Finset (ZMod p →+ Space U W)) (hs : ∀ i, (S i).card ≤ 2^l)
    (hp : 2^(loss (loss (loss n))+1) ≤ p) (D : ℝ) :
    let q := loss (loss (loss n))
    ∃ u v : Point (ZMod p), eps q ≤ pr (allCorners E u v) ∧
      Valid (S 0) D (l+(q+1)) (v.1-u.1) ∧
      Valid (S 1) D (l+(q+1)) (v.2.1-u.2.1) ∧
      Valid (S 2) D (l+(q+1)) (v.2.2-u.2.2) := by
  intro q
  let F := fun i => Valid (S i) D (l+(q+1))
  have H (i) : pr (fun z => ¬ F i z) ≤ eps q := rare _ (hs _) hp
  obtain ⟨a,a',h₁,ha⟩ := two E (first _) he (F 0)
    ((H 0).trans (eps_le (by unfold q loss;omega)))
  obtain ⟨b,b',h₂,hb⟩ := two _ (second _) ha (F 1)
    ((H 1).trans (eps_le (by unfold q loss;omega)))
  obtain ⟨c,c',h₃,hc⟩ := two _ (third _) hb (F 2) (H 2)
  exact ⟨(a,b,c),(a',b',c'),hc,h₁,h₂,h₃⟩

omit [NeZero p] in
theorem incidences {E : Point (ZMod p) → Prop} {u v z : Point (ZMod p)}
    (h : allCorners E u v z) {a b c : ZMod p}
    (ha : a=z.1 ∨ a=u.1 ∨ a=v.1)
    (hb : b=z.2.1 ∨ b=u.2.1 ∨ b=v.2.1)
    (hc : c=z.2.2 ∨ c=u.2.2 ∨ c=v.2.2) : E (a,b,c) := by
  let F := double E (first _) u.1 v.1
  let G := double F (second _) u.2.1 v.2.1
  have hG : G (z.1,z.2.1,c) := by
    rcases hc with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    exact h.2.2
  have hF : F (z.1,b,c) := by
    rcases hb with rfl|rfl|rfl
    · exact hG.1
    · exact hG.2.1
    exact hG.2.2
  rcases ha with rfl|rfl|rfl
  · exact hF.1
  · exact hF.2.1
  exact hF.2.2

#print axioms triple
#print axioms incidences
end Cyclic.Orders.Joint.Probe
end
