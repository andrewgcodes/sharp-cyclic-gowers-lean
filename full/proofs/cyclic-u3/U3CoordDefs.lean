import CoordTarget
import Mathlib.Tactic.FinCases

/-! The standard simultaneous Heisenberg product for the cyclic U³ theorem. -/
noncomputable section
namespace Cyclic.U3
open Coord
open scoped BigOperators
set_option autoImplicit false
variable {d e N : ℕ}

@[ext] structure H (d : ℕ) where
  s : Vec d
  t : Vec d
  z : Vec d

namespace H
instance : One (H d) := ⟨⟨0,0,0⟩⟩
instance : Mul (H d) := ⟨fun x y => ⟨x.s+y.s,x.t+y.t,x.z+y.z+x.t*y.s⟩⟩
instance : Inv (H d) := ⟨fun x => ⟨-x.s,-x.t,-x.z+x.t*x.s⟩⟩

@[simp] lemma one_s : (1 : H d).s = 0 := rfl
@[simp] lemma one_t : (1 : H d).t = 0 := rfl
@[simp] lemma one_z : (1 : H d).z = 0 := rfl
@[simp] lemma mul_s (x y : H d) : (x*y).s = x.s+y.s := rfl
@[simp] lemma mul_t (x y : H d) : (x*y).t = x.t+y.t := rfl
@[simp] lemma mul_z (x y : H d) : (x*y).z = x.z+y.z+x.t*y.s := rfl
@[simp] lemma inv_s (x : H d) : x⁻¹.s = -x.s := rfl
@[simp] lemma inv_t (x : H d) : x⁻¹.t = -x.t := rfl
@[simp] lemma inv_z (x : H d) : x⁻¹.z = -x.z+x.t*x.s := rfl

instance : Group (H d) where
  one_mul := by intro x; ext <;> simp
  mul_one := by intro x; ext <;> simp
  mul_assoc := by intro x y z; ext <;> simp <;> ring
  inv_mul_cancel := by intro x; ext <;> simp

instance : Norm (H d) := ⟨fun x => max ‖x.s‖ (max ‖x.t‖ ‖x.z‖)⟩
lemma norm_def (x : H d) : ‖x‖ = max ‖x.s‖ (max ‖x.t‖ ‖x.z‖) := rfl
lemma norm_s (x : H d) : ‖x.s‖ ≤ ‖x‖ := le_max_left _ _
lemma norm_t (x : H d) : ‖x.t‖ ≤ ‖x‖ := le_trans (le_max_left _ _) (le_max_right _ _)
lemma norm_z (x : H d) : ‖x.z‖ ≤ ‖x‖ := le_trans (le_max_right _ _) (le_max_right _ _)
lemma nonneg (x : H d) : 0 ≤ ‖x‖ := (norm_nonneg _).trans x.norm_s
lemma abs_s (x : H d) (i : Fin d) : |x.s i| ≤ ‖x‖ := (abs_coord_le _ i).trans x.norm_s
lemma abs_t (x : H d) (i : Fin d) : |x.t i| ≤ ‖x‖ := (abs_coord_le _ i).trans x.norm_t
lemma abs_z (x : H d) (i : Fin d) : |x.z i| ≤ ‖x‖ := (abs_coord_le _ i).trans x.norm_z

def Lattice (g : H d) := integral g.s ∧ integral g.t ∧ integral g.z
def EquivMod (g h : H d) := Lattice (g⁻¹*h)
def Linear (N : ℕ) (g : H d) := Lattice (g^N)
def orbit [NeZero N] (g : H d) (n : ZMod N) := g^n.val
def append (g : H d) (h : H e) : H (d+e) :=
  ⟨Fin.append g.s h.s,Fin.append g.t h.t,Fin.append g.z h.z⟩
def left (x : H (d+e)) : H d :=
  ⟨fun i => x.s (i.castAdd e),fun i => x.t (i.castAdd e),fun i => x.z (i.castAdd e)⟩
def right (x : H (d+e)) : H e :=
  ⟨fun i => x.s (i.natAdd d),fun i => x.t (i.natAdd d),fun i => x.z (i.natAdd d)⟩

def key (a : Fin 3) (i : Fin d) := finProdFinEquiv (a,i)
def get (x : H d) : Fin 3 → Vec d
  | 0 => x.s
  | 1 => x.t
  | 2 => x.z

def pack (x : H d) : Vec (3*d) :=
  fun j => x.get (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
def read (x : Vec (3*d)) : H d :=
  ⟨fun i => x (key 0 i),fun i => x (key 1 i),fun i => x (key 2 i)⟩

lemma keys {P : Fin (3*d) → Prop} (h : ∀ a i, P (key a i)) : ∀ i, P i := by
  intro j
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact h a i

@[simp] lemma pack_key (x : H d) (a : Fin 3) (i : Fin d) : x.pack (key a i) = x.get a i := by
  unfold pack key; rw [Equiv.symm_apply_apply]

@[simp] lemma read_pack (x : H d) : read x.pack = x := by ext <;> simp [read,get]

@[simp] lemma pack_read (x : Vec (3*d)) : (read x).pack = x := by
  funext i; revert i; refine keys ?_
  intro a i
  rw [pack_key]
  fin_cases a <;> rfl

lemma read_inj {x y : Vec (3*d)} (h : read x = read y) : x = y := by simpa using congrArg pack h

lemma integral_iff (x : Vec (3*d)) : integral x ↔ (read x).Lattice := by
  refine ⟨fun h => ⟨fun i => h _,fun i => h _,fun i => h _⟩,?_⟩
  rintro ⟨hs,ht,hz⟩
  unfold integral
  refine keys ?_
  intro a i
  fin_cases a
  · exact hs i
  · exact ht i
  · exact hz i

lemma Lattice.mul {x y : H d} (hx : x.Lattice) (hy : y.Lattice) : (x*y).Lattice := by
  have add {a b : Vec d} (ha : integral a) (hb : integral b) : integral (a+b) := by
    intro i
    obtain ⟨m,hm⟩ := ha i
    obtain ⟨n,hn⟩ := hb i
    exact ⟨m+n,by simp [hm,hn]⟩
  refine ⟨add hx.1 hy.1,add hx.2.1 hy.2.1, add (add hx.2.2 hy.2.2) ?_⟩
  intro i
  obtain ⟨m,hm⟩ := hx.2.1 i
  obtain ⟨n,hn⟩ := hy.1 i
  exact ⟨m*n,by simp [hm,hn]⟩

def weight (i : Fin (3*d)) := if i.val < 2*d then 1 else (2:ℕ)
lemma key_val (a : Fin 3) (i : Fin d) : (key a i).val = i.val + d * a.val := rfl
@[simp] lemma weight_zero (i : Fin d) : weight (key 0 i) = 1 := by
  unfold weight; rw [key_val]; simp; omega
@[simp] lemma weight_one (i : Fin d) : weight (key 1 i) = 1 := by
  unfold weight; rw [key_val]; simp; omega
@[simp] lemma weight_two (i : Fin d) : weight (key 2 i) = 2 := by
  unfold weight; rw [key_val]; norm_num; omega

def join (x y : Vec (3*d)) := pack (read x * read y)

lemma law (i : Fin (3*d)) : Cross weight (weight i)
    (fun x y => join x y i - (x i + y i)) := by
  revert i
  refine keys ?_
  intro a i
  fin_cases a
  · simp [join,get,read]; exact Cross.zero
  · simp [join,get,read]; exact Cross.zero
  · simp [join,get,read]
    simpa only [weight_one,weight_zero] using!
      (Cross.pair (w := weight) (key 1 i) (key 0 i))

lemma ordered (x y : Vec (3*d))
    (ho : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) : join x y = x+y := by
  apply read_inj
  rw [join, read_pack]
  have h (i : Fin d) : x (key 1 i) * y (key 0 i) = 0 := by
    by_contra he
    have h' := ho _ _ (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)
    rw [Fin.le_def,key_val,key_val] at h'
    simp at h'
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) h'
  ext <;> simp [read,h]

def model (d : ℕ) : Model (3*d) where
  w := weight
  positive _ := by unfold weight; split <;> decide
  degree _ := by unfold weight; split <;> decide
  sorted := by intro i j h; unfold weight; split_ifs <;> omega
  mul := join
  assoc := by intro x y z; simp [join,mul_assoc]
  ordered := ordered
  law := law
  mul_integral := by
    intro x y hx hy
    rw [integral_iff,join,read_pack]
    exact ((integral_iff _).mp hx).mul ((integral_iff _).mp hy)

def dist (x y : H d) : ℝ := (model d).dist x.pack y.pack
def Invariant (F : H d → ℂ) : Prop := ∀ x b, Lattice b → F (x*b) = F x
def Decoder (A L : ℝ) (F : H d → ℂ) : Prop :=
  (∀ x, ‖F x‖ ≤ A) ∧ ∀ x y, ‖F x - F y‖ ≤ L * dist x y

end H

def Test [NeZero N] (D : ℕ) (L : ℝ) (B : ZMod N → ℂ) : Prop :=
  ∃ d ≤ D, ∃ g : H d, g.Linear N ∧ ∃ F, H.Decoder 1 L F ∧ ∀ n, F (g.orbit n) = B n

def Target [NeZero N] (D : ℕ) (η : ℝ) (f : ZMod N → ℂ) : Prop :=
  ∃ d ≤ D, ∃ g : H d, g.Linear N ∧ ∃ F : H d → ℂ, ∃ A L : ℝ,
    0 ≤ A ∧ 0 ≤ L ∧ A+L ≤ 1 ∧ H.Decoder A L F ∧ η ≤ ‖𝔼 n, f n * F (g.orbit n)‖

#print axioms H.model
end Cyclic.U3
