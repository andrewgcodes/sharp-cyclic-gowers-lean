import OrdersHistoricalReference
import OrdersOrderedNearFour
import OrdersStarGrid

/-! A whole vector of reference values is read by one ordinary
lift. The lift can be selected on one projected axis while
preserving a dense set of triples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {p n A B : ℕ} {V Y : Type} [AddCommGroup V] [Module ℝ V]

def Readable (n : ℕ) (P : ZMod p → Prop) (g : ZMod p → V) :=
  ∃ (r : ℕ) (Z : ZMod p → Vec r) (U : Vec r →ₗ[ℝ] V) (c : V),
    Lifts n Z ∧ ∀ x, P x → g x = c + U (Z x)

lemma Readable.trim {P Q : ZMod p → Prop} {g : ZMod p → V}
    (h : Readable n P g) (hq : ∀ x, Q x → P x) :
    Readable n Q g := by
  obtain ⟨r,Z,U,c,hZ,h⟩ := h
  exact ⟨r,Z,U,c,hZ,fun x hx => h x (hq x hx)⟩

lemma Readable.kill {P : ZMod p → Prop} {g : ZMod p → V} (h : Readable n P g) :
    ∃ (r : ℕ) (Z : ZMod p → Vec r), Lifts n Z ∧
    ∀ {J : Type} [Fintype J] (x : J → ZMod p) (w : J → ℤ),
      (∀ j, w j ≠ 0 → P (x j)) → (∑ j, w j = 0) → Menu.eval (Z ∘ x) w = 0 →
      Menu.eval (g ∘ x) w = 0 := by
  obtain ⟨r,Z,U,c,hZ,h⟩ := h
  refine ⟨r,Z,hZ,?_⟩
  intro J _ x w hx hw he
  rw [Menu.eval_eq (f:=g ∘ x) (g:=fun j => c + U ((Z ∘ x) j)) w (fun j hj => h _ (hx j hj))]
  have H : Menu.eval (fun j => U ((Z ∘ x) j)) w = 0 :=
    (Menu.eval_map U.toAddMonoidHom (Z ∘ x) w).trans (by rw [he,map_zero])
  have hz : Menu.eval (fun _ : J => c) w = 0 := by rw [Menu.eval_constant,hw,zero_smul]
  rw [show Menu.eval (fun j => c + U ((Z ∘ x) j)) w =
      Menu.eval (fun _ => c) w + Menu.eval (fun j => U ((Z ∘ x) j)) w by
    simp only [Menu.eval,smul_add,sum_add_distrib],hz,H,add_zero]

def axisDom {H : Type} (e : H × (H × H) ≃ Point H) (D : Point H → Prop) (x : H) :=
  ∃ y, D (e (x,y))

theorem read_axis (A : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (e : Point (ZMod p) ≃ Point (ZMod p))
      (D : Point (ZMod p) → Prop) (g : ZMod p → V),
      eps (A*n) ≤ pr D → Freiman (axisDom e D) g →
      ∃ E, (∀ z, E z → D z) ∧ eps (B*n) ≤ pr E ∧ Readable (B*n) (axisDom e E) g := by
  obtain ⟨C,hC,H⟩ := NearFour.graph_lifts (A+1) (by omega)
  refine ⟨C+A+1,by omega,fun n hn p _ e D g hd hf => ?_⟩
  have hle : A*n+1 ≤ (A+1)*n := by rw [add_mul,one_mul]; omega
  obtain ⟨F,hF,hf',hr⟩ := pull_projection (fun z => D (e z))
    (hd.trans_eq (Ordered.pr_bij e D).symm) (fun P => Readable (C*n) P g)
    (fun _ _ h h' => h.trim h') (m:=C*n) (fun P hP hp =>
      H n hn P g ((eps_le hle).trans hp) (fun x y z w hx hy hz hw =>
        hf x y z w (hP _ hx) (hP _ hy) (hP _ hz) (hP _ hw)))
  let E := fun z => F (e.symm z)
  refine ⟨E,fun z hz => by simpa using hF _ (show F (e.symm z) from hz),?_,?_⟩
  · rw [show C+A+1 = C+(A+1) by omega,add_mul]
    exact (eps_le (Nat.add_le_add_left hle _)).trans
      (hf'.trans_eq (Ordered.pr_bij e.symm F).symm)
  obtain ⟨r,Z,U,c,hZ,hg⟩ := hr
  refine ⟨r,Z,U,c,hZ.mono (Nat.mul_le_mul_right _ (by omega)),?_⟩
  rintro x ⟨y,hy⟩
  exact hg x ⟨y,by simpa [E] using hy⟩

#print axioms Readable.kill
#print axioms read_axis
end Cyclic.Orders.Joint.Response
end
