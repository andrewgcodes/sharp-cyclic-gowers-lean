import OrdersNetworkHaar
import SharpCoordExt

/-! Compare affine samples one filtration layer at a time. A
translation supported from layer k onwards acts additively through
weight k. Integral errors there can be moved to the right. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model.Sample
open MeasureTheory Filter
open Cyclic.Sharp (Torus)
open scoped Classical
set_option autoImplicit false
variable {d k n m : ℕ} (G : Model d)

abbrev Domain (d : ℕ) := Torus d × Torus d
abbrev Points (G : Model d) := G.Space × G.Space

def uniform (d : ℕ) := (Sharp.haar d).prod (Sharp.haar d)
instance uniform_prob (d : ℕ) : IsProbabilityMeasure (uniform d) := by unfold uniform; infer_instance

def mask (G : Model d) (k : ℕ) (v : Vec d) : Vec d := fun i => if G.w i < k then 0 else v i
def shift (x : Torus d) (v : Vec d) := x + Sharp.Ext.torus v
def rep (x : Torus d) := Sharp.Ext.rep x
def error (x : Torus d) (v : Vec d) := rep (shift x v) - (rep x + v)

lemma mask_level (v : Vec d) : G.level k (mask G k v) :=
  fun _ hi => if_pos hi

lemma error_integral (x : Torus d) (v : Vec d) : integral (error x v) := by
  intro i
  refine ⟨-Sharp.Ext.floorTuple (rep x + v) i,?_⟩
  have he : shift x v = Sharp.Ext.torus (rep x + v) := by
    rw [Sharp.Ext.torus_add,rep,Sharp.Ext.torus_rep]
    rfl
  simp only [error,he,Pi.sub_apply,rep,Sharp.Ext.rep_torus,Int.cast_neg]
  ring

lemma error_level (x : Torus d) {v : Vec d} (hv : G.level k v) :
    G.level k (error x v) := by
  intro i hi
  have he : shift x v i = x i := by simp [shift,Sharp.Ext.torus,hv i hi]
  simp only [error,Pi.sub_apply,Pi.add_apply,hv i hi,add_zero,rep,Sharp.Ext.rep,he,sub_self]

lemma rep_shift (x : Torus d) (v : Vec d) :
    rep (shift x v) = rep x + v + error x v := (add_sub_cancel _ _).symm

lemma mask_shift (x : Torus d) {v : Vec d} (hv : G.level k v) :
    mask G k (rep (shift x v)) = mask G k (rep x) + v + error x v := by
  rw [rep_shift]
  funext i
  by_cases hi : G.w i < k
  · simp [mask,hi,hv i hi,error_level G x hv i hi]
  simp [mask,hi]

def pos (n : ℕ) (p : Domain d) : Vec d := rep p.1 + (n:ℝ) • rep p.2
def move (a b : Vec d) (p : Domain d) : Domain d := (shift p.1 a,shift p.2 b)

lemma pos_move (n : ℕ) (a b : Vec d) (p : Domain d) :
    pos n (move a b p) = pos n p + (a + (n:ℝ) • b) +
      (error p.1 a + (n:ℝ) • error p.2 b) := by
  simp only [pos,move,rep_shift,smul_add]
  abel

lemma int_sum {a b : Vec d} (ha : integral a) (hb : integral b) (n : ℕ) :
    integral (a + (n:ℝ) • b) := by
  intro i
  obtain ⟨u,hu⟩ := ha i
  obtain ⟨v,hv⟩ := hb i
  exact ⟨u+(n:ℤ)*v,by simp [hu,hv]⟩

lemma level_sum {a b : Vec d} (ha : G.level k a) (hb : G.level k b) (n : ℕ) :
    G.level k (a + (n:ℝ) • b) := by
  intro i hi
  simp [ha i hi,hb i hi]

lemma solve {u v : Vec d} (hn : n ≠ m) (hu : G.level k u) (hv : G.level k v) :
    ∃ a b : Vec d, G.level k a ∧ G.level k b ∧
      a + (n:ℝ) • b = u ∧ a + (m:ℝ) • b = v := by
  let b := ((m:ℝ)-n)⁻¹ • (v-u)
  have hb : G.level k b := by intro i hi; simp [b,hv i hi,hu i hi]
  have h : (m:ℝ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.symm)
  refine ⟨u - (n:ℝ) • b,b,?_,hb,sub_add_cancel _ _,?_⟩
  · intro i hi
    simp [hu i hi,hb i hi]
  have he : ((m:ℝ)-n) • b = v-u := smul_inv_smul₀ h _
  rw [sub_smul] at he
  rw [sub_add_eq_add_sub,add_sub_assoc,he,add_sub_cancel]

def Aligned (G : Model d) (k : ℕ) (x y : Vec d) : Prop :=
  ∃ b : Vec d, G.level k b ∧ integral b ∧ G.Agree (k+1) x (y+b)

lemma act_move {u b : Vec d} (hu : G.level k u) (hb : G.level k b) (hi : integral b)
    (g x : Vec d) :
    Aligned G k (G.mul (g+u+b) x) (G.mul u (G.mul g x)) := by
  have ha : G.Agree k (g+u+b) g := by
    intro i h
    simp [hu i h,hb i h]
  refine ⟨b,hb,hi,fun i h => ?_⟩
  have he := G.cross_congr (G.law i) (x := g+u+b) (x' := g) (y := x) (y' := x)
    (fun j hj => ha j (by omega)) (fun _ _ => rfl)
  rw [Pi.add_apply,G.mul_low hu (G.level_one _) i (by omega)]
  simp only [Pi.add_apply] at he
  linarith

lemma pair_move {a b : Vec d} (ha : G.level k a) (hb : G.level k b) (p : Domain d)
    (x : Vec d) (n : ℕ) :
    Aligned G k (G.mul (pos n (move a b p)) x) (G.mul (a+(n:ℝ) • b) (G.mul (pos n p) x)) := by
  rw [pos_move]
  exact act_move G (level_sum G ha hb n) (level_sum G (error_level G _ ha)
    (error_level G _ hb) n) (int_sum (error_integral _ _) (error_integral _ _) n) _ _

lemma mask_move {x y : Vec d} (hxy : G.Agree k x y) (p : Torus d) :
    Aligned G k (G.mul (mask G k (rep (shift p (y-x)))) x) (G.mul (mask G k (rep p)) y) := by
  have hv : G.level k (y-x) := fun i h => by simp [hxy i h]
  refine ⟨_,error_level G p hv,error_integral _ _,fun i hi => ?_⟩
  rw [Pi.add_apply,G.mul_low (mask_level G _) (G.level_one x) i (by omega),
    G.mul_low (mask_level G _) (G.level_one y) i (by omega),mask_shift G p hv]
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

def Ignores (G : Model d) (k : ℕ) (F : Points G → ℝ) : Prop :=
  ∀ x y u v, G.Agree k x u → G.Agree k y v →
    F (G.project x,G.project y) = F (G.project u,G.project v)

lemma test_eq {F : Points G → ℝ} (hF : Ignores G (k+1) F) {x y u v : Vec d}
    (hx : Aligned G k x u) (hy : Aligned G k y v) :
    F (G.project x,G.project y) = F (G.project u,G.project v) := by
  obtain ⟨a,ha,hA,he⟩ := hx
  obtain ⟨b,hb,hB,hf⟩ := hy
  rw [G.project_eq.mpr (G.equiv_mul hA u),G.project_eq.mpr (G.equiv_mul hB v)]
  apply hF
  · intro i hi
    rw [G.mul_low (G.level_one u) ha i (by omega)]
    exact he i hi
  intro i hi
  rw [G.mul_low (G.level_one v) hb i (by omega)]
  exact hf i hi

#print axioms solve
#print axioms pair_move
#print axioms mask_move
#print axioms test_eq
end Cyclic.Orders.Nil.Model.Sample
