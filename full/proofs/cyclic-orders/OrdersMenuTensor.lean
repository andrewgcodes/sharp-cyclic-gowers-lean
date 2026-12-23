import OrdersMenuSum
import OrdersResponsePrepare

/-! The full bilinear input includes both marginals and the
constant. The two maps read arbitrary real coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec BiAffine)
open NearFour.Exact.Pivot (axis expansion)
open Response (Form)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {r s d n : ℕ}

abbrev Index (r s : ℕ) := Option (Fin r) × Option (Fin s)

def aug (x : Vec r) : Option (Fin r) → ℝ
  | none => 1
  | some i => x i

def tensor (x : Vec r) (y : Vec s) (ij : Index r s) := aug x ij.1 * aug y ij.2

def read (P : Form r s V) (z : Index r s → ℝ) : V :=
  z (none,none) • P.const +
  P.left (fun i => z (some i,none)) +
  P.right (fun i => z (none,some i)) +
  ∑ i : Fin r, P.bil (axis i) (fun j => z (some i,some j))

lemma read_add (P : Form r s V) (z w : Index r s → ℝ) :
    read P (z+w) = read P z + read P w := by
  have hh {m : ℕ} (f : Fin m → Index r s) : (fun i => (z+w) (f i)) =
      (fun i => z (f i)) + (fun i => w (f i)) := rfl
  have ht (i : Fin r) := hh (fun j : Fin s => (some i,some j))
  unfold read
  rw [hh (fun i : Fin r => (some i,none)),hh (fun i : Fin s => (none,some i))]
  simp_rw [ht,map_add,Pi.add_apply,add_smul,sum_add_distrib]
  abel

@[simp] lemma read_zero (P : Form r s V) : read P 0 = 0 :=
  add_left_cancel ((read_add P 0 0).symm.trans (congrArg (read P) (add_zero _)) |>.trans (add_zero _).symm)

lemma read_tensor (P : Form r s V) (x : Vec r) (y : Vec s) :
    read P (tensor x y) = P.eval x y := by
  have hb : (∑ i : Fin r, P.bil (axis i) (fun j => x i*y j)) = P.bil x y := by
    conv_rhs => rw [← expansion x,map_sum,LinearMap.sum_apply]
    apply sum_congr rfl
    intro i _
    change P.bil (axis i) (x i • y) = _
    rw [map_smul,map_smul,LinearMap.smul_apply]
  simp only [read,tensor,aug,one_mul,mul_one,one_smul,hb,Form.eval]

def lift (Q : BiAffine r s) : Form r s ℝ := ⟨Q.const,Q.left,Q.right,Q.bil⟩

def source (P : Form r s V) (Q : Fin d → BiAffine r s) (U : Fin d → V)
    (D : ℕ) {l : ℕ} (cols : Fin l → Index r s → ℝ) : Sheet (Index r s) (Fin d) V l where
  D := D
  cols := cols
  Q := ⟨⟨fun z i => read (lift (Q i)) z,by funext i; simp⟩,
    fun x y => funext fun i => read_add _ x y⟩
  read := ⟨⟨fun z => read P z.1 + ∑ j, z.2 j • U j,by simp⟩,by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,read_add,Pi.add_apply,add_smul,sum_add_distrib]
    abel⟩

theorem encoded (P : Form r s V) (Q : Fin d → BiAffine r s) (U : Fin d → V)
    (D : ℕ) {l : ℕ} (cols : Fin l → Index r s → ℝ)
    {x : Vec r} {y : Vec s} {e : Vec d}
    (he : ∀ i, ∃ z : ℤ, e i - (Q i).eval x y = z) :
    let M := source P Q U D cols
    Integral (e - M.Q (tensor x y)) ∧
    M.read (tensor x y,e) = P.eval x y + ∑ j, e j • U j := by
  refine ⟨fun i => ?_,?_⟩
  · change ∃ z : ℤ, e i - read (lift (Q i)) (tensor x y) = z
    rw [read_tensor]
    exact he i
  change read P (tensor x y) + _ = _
  rw [read_tensor]

#print axioms encoded
end Cyclic.Orders.Joint.Menu
end
