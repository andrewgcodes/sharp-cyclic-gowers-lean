import OrdersControlBinomial
import OrdersDenomMatrixDefs

/-! Index set and basis for right translation on weighted polynomials. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical
set_option autoImplicit false
variable {d : ℕ}

def weight (w a : Fin d → ℕ) := ∑ i, w i * a i

abbrev Index (G : Model d) := {a : Fin d → ℕ // weight G.w a ≤ G.step}

lemma coord_le (G : Model d) (a : Fin d → ℕ) (i : Fin d) : a i ≤ weight G.w a :=
  (Nat.le_mul_of_pos_left (a i) (G.positive i)).trans
    (single_le_sum (f := fun j => G.w j * a j) (fun _ _ => Nat.zero_le _) (mem_univ i))

instance indexFintype (G : Model d) : Fintype (Index G) := by
  let e : Index G → Fin d → Fin (G.step+1) := fun a i =>
    ⟨a.val i,Nat.lt_succ_of_le ((coord_le G a.val i).trans a.property)⟩
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  exact Fintype.ofInjective e hi

def mon (a : Fin d → ℕ) (x : Vec d) := ∏ i, Period.bin (a i) (x i)

def Represents (G : Model d) (f : Vec d → ℝ) (c : Index G → ℝ) : Prop :=
  ∀ x, f x = ∑ a, c a * mon a.val x

@[simp] theorem mon_zero (x : Vec d) : mon 0 x = 1 := by simp [mon]

@[simp] theorem weight_zero (w : Fin d → ℕ) : weight w 0 = 0 := by simp [weight]

theorem weight_add (w a b : Fin d → ℕ) :
    weight w (a+b) = weight w a + weight w b := by
  simp [weight,mul_add,sum_add_distrib]

theorem weight_single (w : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    weight w (Pi.single i n) = w i * n := by
  simp [weight,Pi.single_apply,mul_ite]

def zero (G : Model d) : Index G := ⟨0,by simp⟩

def single (G : Model d) (i : Fin d) : Index G :=
  ⟨Pi.single i 1,by rw [weight_single,mul_one];exact G.degree i⟩

def grade (G : Model d) (a : Index G) := weight G.w a.val

end Cyclic.Orders.Nil.Bin
end
