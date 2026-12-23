import SharpControlSparseChart
import SharpControlKernelExact

/-!
# Split coordinate data allowing a real kernel

The passive coordinates need only distinguish the retained information.
The real kernel must be stable under conjugation by the active section.
The lattice condition concerns lifting passive values, not points.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse
set_option autoImplicit false
variable {d r n : ℕ}

structure QuotSplit (G : Model d) (r : ℕ) {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (τ : ι) (C : ι → Matrix κ κ ℚ) where
  a : Vec d → Vec r
  x : Vec d → κ → ℝ
  v : Vec d → ι → ℝ
  sec : Vec r →ₗ[ℝ] Vec d
  a_deg : ∀ i, Weighted G.w 1 (fun g => a g i)
  x_deg : ∀ i, Weighted G.w 1 (fun g => x g i)
  v_deg : ∀ i, Weighted G.w (Shift.centerWt τ i) (fun g => v g i)
  a_sec : ∀ u, a (sec u) = u
  x_sec : ∀ u, x (sec u) = 0
  sec_int : ∀ u, integral u → integral (sec u)
  passive : ∀ g h, a g = 0 → a h = 0 → ∀ i,
    v (G.mul g h) i = v g i + v h i + rationalBil (C i) (x g) (x h)
  normal : ∀ g, a g = 0 → x g = 0 → v g = 0 → ∀ u,
    v (G.mul (G.inv (sec u)) (G.mul g (sec u))) = 0
  lift : ∀ g, a g = 0 → (∀ j, Whole (x g j)) → (∀ i, Whole (v g i)) →
    ∃ y, integral y ∧ a y = 0 ∧ x y = x g ∧ v y = v g

namespace QuotSplit
variable {ι κ : Type} [Fintype κ] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ} (S : QuotSplit G r τ C)

def Kernel (g : Vec d) : Prop := S.a g = 0 ∧ S.x g = 0 ∧ S.v g = 0

def Invariant (F : Vec d → ℂ) : Prop :=
  ∀ x k, S.Kernel k → F (G.mul x k) = F x

def residue (g : Vec d) (u : Vec r) :=
  G.mul (G.inv (S.sec (u + S.a g))) (G.mul g (S.sec u))

lemma active_mul (g h : Vec d) : S.a (G.mul g h) = S.a g + S.a h :=
  funext fun i => (S.a_deg i).horizontal le_rfl g h

lemma horizontal_mul (g h : Vec d) : S.x (G.mul g h) = S.x g + S.x h :=
  funext fun i => (S.x_deg i).horizontal le_rfl g h

lemma active_zero : S.a 0 = 0 := by simpa only [map_zero] using S.a_sec 0
lemma horizontal_zero : S.x 0 = 0 := by simpa only [map_zero] using S.x_sec 0

lemma active_inv (g : Vec d) : S.a (G.inv g) = -S.a g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← S.active_mul,G.inv_mul,S.active_zero]

lemma horizontal_inv (g : Vec d) : S.x (G.inv g) = -S.x g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← S.horizontal_mul,G.inv_mul,S.horizontal_zero]

lemma active_vanish {g : Vec d} (hg : G.level n g) (hn : 1 < n) : S.a g = 0 :=
  funext fun i => (S.a_deg i).vanish hg hn

lemma horizontal_vanish {g : Vec d} (hg : G.level n g) (hn : 1 < n) : S.x g = 0 :=
  funext fun i => (S.x_deg i).vanish hg hn

lemma active_residue (g : Vec d) (u : Vec r) : S.a (S.residue g u) = 0 := by
  rw [residue,S.active_mul,S.active_inv,S.a_sec,S.active_mul,S.a_sec]
  abel

lemma horizontal_residue (g : Vec d) (u : Vec r) : S.x (S.residue g u) = S.x g := by
  rw [residue,S.horizontal_mul,S.horizontal_inv,S.x_sec,S.horizontal_mul,S.x_sec]
  simp

lemma recover (g : Vec d) : G.mul (S.sec (S.a g)) (S.residue g 0) = g := by
  rw [residue,zero_add,map_zero,G.mul_zero,G.mul_inv_cancel]

lemma residue_mul (g h : Vec d) (u : Vec r) :
    S.residue (G.mul g h) u = G.mul (S.residue g (u + S.a h)) (S.residue h u) := by
  have he : u + S.a (G.mul g h) = u + S.a h + S.a g := by rw [S.active_mul]; abel
  simp only [residue,he,G.assoc,G.mul_inv_cancel]

lemma sec_reg : Reg G S.sec :=
  fun i => Degree.mono (G.positive i) (linear_degree S.sec i)

lemma shift_reg (a : Vec r) : Reg G (fun u => S.sec (u+a)) := by
  intro i
  simp only [map_add,Pi.add_apply]
  exact (S.sec_reg i).add (.const _ _)

lemma residue_drop {g : Vec d} (hg : G.level n g) : Drops G n (S.residue g) := by
  have hg' : Drops G (r := r) n (fun _ => g) := fun i => Drop.const (hg i)
  refine drop_quotient ((Reg.const G g).mul S.sec_reg) (S.shift_reg (S.a g)) ?_
  intro i
  have he : Drop (r := r) n (G.w i) (fun _ => S.sec (S.a g) i) := by
    apply Drop.const
    intro hi
    rw [S.active_vanish hg ((G.positive i).trans_lt hi),map_zero,Pi.zero_apply]
  have h := drop_cross (G.law i) hg' S.sec_reg
  convert ((hg' i).sub he).add h using 1
  funext u
  simp only [Pi.sub_apply,map_add,Pi.add_apply]
  ring

lemma central_drop {g : Vec d} (hg : G.level n g) (i : ι) :
    Drop n (Shift.centerWt τ i) (fun u => S.v (S.residue g u) i) :=
  (S.v_deg i).drop (S.residue_drop hg)

lemma continuous_a : Continuous S.a := continuous_pi fun i => (S.a_deg i).continuous
lemma continuous_x : Continuous S.x := continuous_pi fun i => (S.x_deg i).continuous
lemma continuous_v : Continuous S.v := continuous_pi fun i => (S.v_deg i).continuous

lemma continuous_residue (u : Vec r) : Continuous (fun g => S.residue g u) :=
  G.continuous_mul.comp ((G.continuous_inv.comp
    (S.sec.continuous_of_finiteDimensional.comp (continuous_const.add S.continuous_a))).prodMk
    (G.continuous_mul.comp (continuous_id.prodMk continuous_const)))

#print axioms residue_mul
#print axioms horizontal_residue
#print axioms central_drop
#print axioms continuous_residue
end QuotSplit
end Cyclic.Sharp.Transfer
