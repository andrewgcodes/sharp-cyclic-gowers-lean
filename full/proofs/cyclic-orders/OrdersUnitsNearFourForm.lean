import OrdersUnitsNearFourQuad

/-! Ordinary quadratic forms suffice. The two inputs of a bilinear
form are assigned disjoint visible slots and the separate clock is
absent from their concatenation. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical
set_option autoImplicit false
variable {r s n : ℕ}

def Form (f : Vec n → ℝ) : Prop := ∃ a : Quad n, ∀ x, eval a x = f x

lemma eval_add (a b : Quad n) (x : Vec n) : eval (a+b) x = eval a x + eval b x := by
  simp only [eval,lin,Pi.add_apply,add_mul,sum_add_distrib]

lemma eval_scale (a : Quad n) (c : ℝ) (x : Vec n) : eval (c • a) x = c * eval a x := by
  simp only [eval,lin,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

namespace Form
variable {f g : Vec n → ℝ}

lemma add (hf : Form f) (hg : Form g) : Form (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => by rw [eval_add,ha,hb]⟩

lemma scale (c : ℝ) (hf : Form f) : Form (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨c • a,fun x => by rw [eval_scale,ha]⟩

lemma atom (i j : Fin (n+1)) : Form (fun x : Vec n => aug x i * aug x j) := by
  refine ⟨fun a b => if a=i then (if b=j then 1 else 0) else 0,fun x => ?_⟩
  simp [eval,lin,square,ite_mul]

lemma const (c : ℝ) : Form (fun _ : Vec n => c) := by
  simpa only [aug_zero,mul_one] using (atom (n:=n) 0 0).scale c

lemma single (i : Fin n) : Form (fun x : Vec n => x i) := by
  simpa only [aug_succ,aug_zero,mul_one] using atom i.succ 0

lemma prod (i j : Fin n) : Form (fun x : Vec n => x i * x j) := by
  simpa only [aug_succ] using atom i.succ j.succ

lemma sum {I : Type} [Fintype I] {F : I → Vec n → ℝ} (h : ∀ i, Form (F i)) :
    Form (fun x => ∑ i, F i x) := by
  suffices ∀ t : Finset I, Form (fun x => ∑ i ∈ t, F i x) from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i t hi ih => simp only [sum_insert hi]; exact (h i).add ih

lemma expand (x : Vec r) : ∑ i, x i • (Pi.single i (1:ℝ) : Vec r) = x := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

lemma linear_eval (L : Vec r →ₗ[ℝ] ℝ) (x : Vec r) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [← expand x,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma linear (L : Vec r →ₗ[ℝ] ℝ) (i : Fin r → Fin n) :
    Form (fun v : Vec n => L (v ∘ i)) := by
  rw [show (fun v : Vec n => L (v ∘ i)) =
    (fun v => ∑ j, L (Pi.single j 1)*v (i j)) from funext fun _ => linear_eval L _]
  exact sum (F := fun j v => L (Pi.single j 1)*v (i j)) fun j => (single _).scale _

lemma bilinear_eval (L : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ) (x : Vec r) (y : Vec s) :
    L x y = ∑ i, ∑ j, L (Pi.single i 1) (Pi.single j 1) * (x i*y j) := by
  conv_lhs => rw [← expand x,map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,linear_eval,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma bilinear (L : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ) (i : Fin r → Fin n) (j : Fin s → Fin n) :
    Form (fun v : Vec n => L (v ∘ i) (v ∘ j)) := by
  have he : (fun v : Vec n => L (v ∘ i) (v ∘ j)) =
      (fun v => ∑ a, ∑ b, L (Pi.single a 1) (Pi.single b 1) * (v (i a) * v (j b))) :=
    funext fun _ => bilinear_eval _ _ _
  rw [he]
  apply sum (F := fun a v => ∑ b, L (Pi.single a 1) (Pi.single b 1) * (v (i a) * v (j b)))
  intro a
  exact sum (F := fun b v => L (Pi.single a 1) (Pi.single b 1) * (v (i a) * v (j b)))
    fun b => (prod _ _).scale _

end Form

def flatten (P : BiAffine r s) (v : Vec (r+s)) :=
  P.eval (v ∘ Fin.castAdd s) (v ∘ Fin.natAdd r)

lemma flatten_form (P : BiAffine r s) : Form (flatten P) :=
  (((Form.const P.const).add (Form.linear P.left (Fin.castAdd s))).add
    (Form.linear P.right (Fin.natAdd r))).add (Form.bilinear P.bil (Fin.castAdd s) (Fin.natAdd r))

lemma flatten_append (P : BiAffine r s) (x : Vec r) (y : Vec s) :
    flatten P (Fin.append x y) = P.eval x y := by
  have hx : Fin.append x y ∘ Fin.castAdd s = x := funext (Fin.append_left x y)
  have hy : Fin.append x y ∘ Fin.natAdd r = y := funext (Fin.append_right x y)
  rw [flatten,hx,hy]

#print axioms flatten_form
#print axioms flatten_append
end Cyclic.Orders.NearFour.Gate.Compiler
end
