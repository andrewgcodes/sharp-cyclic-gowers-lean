import OrdersMomentsFlagTaper
import OrdersFlagDefs
import OrdersControlExactFourWrap

/-! Fixed-grid centers and one boundary strip. Selection can depend on
the whole cube at this stage. The grid itself depends only on dimension. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Patch
open CenterGuard Gowers
variable {p m r n l : ℕ}

abbrev Cell (m : ℕ) := Fin m → Fin 64
abbrev Pattern (r m : ℕ) := Word r → Cell m

def location (k : Cell m) : Vec m := fun i => (k i).val / (32:ℝ) - 1/2

lemma point_cell {u : ℝ} (hu : |u| ≤ 1/2) :
    ∃ j : Fin 64, |u - ((j.val:ℝ)/32 - 1/2)| ≤ 1/32 := by
  let t := 32*(u+1/2)
  have h₀ : 0 ≤ t := by unfold t;linarith [(abs_le.mp hu).1]
  have h₁ : t < 64 := by unfold t;linarith [(abs_le.mp hu).2]
  have h₂ : ⌊t⌋₊ < 64 := (Nat.floor_lt h₀).mpr (by exact_mod_cast h₁)
  refine ⟨⟨_,h₂⟩,?_⟩
  dsimp only
  rw [abs_le]
  have hleft := Nat.floor_le h₀
  have hright := Nat.lt_floor_add_one t
  unfold t at *
  constructor <;> linarith

lemma cell (U : Fin m → ZMod p) (x : ZMod p) :
    ∃ k : Cell m, ‖tuple U x - location k‖ ≤ 1/32 := by
  choose k hk using fun i => point_cell (center_bound (U i*x))
  refine ⟨k,(pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32)).mpr ?_⟩
  intro i
  exact (Real.norm_eq_abs _).le.trans (hk i)

lemma covered {B : ℝ} (hb : 32 ≤ B) (hl : (2:ℝ)^(4*l) ≤ B)
    (U : Fin m → ZMod p) (x : ZMod p) (h : ¬bad U (eps (4*l)) x) :
    ∃ k : Cell m, cutoff U B (location k) x = 1 := by
  obtain ⟨k,hk⟩ := cell U x
  refine ⟨k,value_one hb ?_ hk⟩
  have hp : 0 < B := by linarith
  have he : 1/B ≤ eps (4*l) := one_div_le_one_div_of_le (by positivity) hl
  have hu : 1/B ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hu)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hi : |center (U i*x)| < 1/2 - eps (4*l) := lt_of_not_ge (fun h' => h ⟨i,h'⟩)
  exact hi.le.trans (sub_le_sub_left he _)

lemma patterns (r m : ℕ) :
    Fintype.card (Pattern r m) = 2^(6*m*2^r) := by
  simp only [Pattern,Cell,Word,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
  rw [pow_mul,pow_mul,show (2:ℕ)^6=64 by norm_num]

def masks (U : Fin m → ZMod p) (B : ℝ) (c : Pattern r m) (w : Word r) :=
  cutoff U B (location (c w))

def core (j : Word r → ZMod p → ℝ) (h : X p r) (x : ZMod p) :=
  ∀ w, j w (vertex h x w) = 1

variable [Fact (Nat.Prime p)]

lemma strip_union (hn : 2 ≤ n) (hm : m ≤ n) (hp : 2^(4*(n+r)) ≤ p)
    (U : Fin m → ZMod p) (h : X p r) :
    Cube.pr (fun x => ∃ w, bad U (eps (4*(n+r))) (vertex h x w)) ≤ 1/2 := by
  let P := bad U (eps (4*(n+r)))
  have hbad : Cube.pr P ≤ eps (n+r) :=
    mass (by omega) (le_trans (by omega) Nat.lt_two_pow_self.le) hp U
  have hshift (w : Word r) : Cube.pr (fun x => P (vertex h x w)) ≤ eps (n+r) :=
    (Cube.pr_shift P (∑ i ∈ w, h i)).le.trans hbad
  refine (Cube.pr_union_bound hshift).trans ?_
  simp only [Counting.size,Word,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ)^r * eps (n+r) = eps n := by rw [eps,eps,pow_add];field_simp
  rw [he]
  exact (eps_le (by omega : 1 ≤ n)).trans (by norm_num [eps])

theorem cover (hn : 2 ≤ n) (hm : m ≤ n) (hp : 2^(4*(n+r)) ≤ p)
    (U : Fin m → ZMod p) (h : X p r) {B : ℝ} (hb : 32 ≤ B)
    (hl : (2:ℝ)^(4*(n+r)) ≤ B) :
    1/2 ≤ Cube.pr (fun x => ∃ c : Pattern r m, core (masks U B c) h x) := by
  have he := strip_union hn hm hp U h
  refine le_trans ?_ (Cube.pr_mono
    (P := fun x => ¬∃ w, bad U (eps (4*(n+r))) (vertex h x w)) ?_)
  · rw [Cube.pr_not]
    linarith only [he]
  intro x hx
  choose c hc using fun w => covered hb hl U (vertex h x w) (fun h' => hx ⟨w,h'⟩)
  exact ⟨c,hc⟩

#print axioms strip_union
#print axioms cover
end Patch
end Cyclic.Orders.Flag
end
