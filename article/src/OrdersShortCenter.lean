import OrdersCoordLayer

/-! The centre in logarithmic coordinates is a real subspace.
Integer powers and polynomial continuation supply stability under
real scalars. Intersecting with rational points defines its rational part. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

variable (G)

def Central (D : Submodule ℚ (VecQ d)) : Prop :=
  ∀ x y, y ∈ realSpace D → G.mul x (G.exp y) = G.mul (G.exp y) x

lemma central_line {x y : Vec d} (h : G.mul x (G.exp y) = G.mul (G.exp y) x) (t : ℝ) :
    G.mul x (G.exp (t • y)) = G.mul (G.exp (t • y)) x := by
  have hp : Commute (G.ofVec x) (G.ofVec (G.exp y)) := h
  have hn (n : ℕ) : G.mul x (G.exp ((n:ℝ) • y)) = G.mul (G.exp ((n:ℝ) • y)) x := by
    rw [G.exp_nat]
    have hh := hp.pow_right n
    rw [← G.ofVec_pow] at hh
    exact hh.eq
  have hc (i) : realCurve.deg (G.w i) (fun _ => x i) := realCurve.const _
  have he (i) : realCurve.deg (G.w i) (fun a => G.exp (a • y) i) := G.exp_degree y i
  funext i
  exact realCurve_ext
    (PolynomialOps.prod realCurve (G := G) (p := fun _ => x) (q := fun a => G.exp (a • y)) hc he i)
    (PolynomialOps.prod realCurve (G := G) (p := fun a => G.exp (a • y)) (q := fun _ => x) he hc i)
    (fun n => congrFun (hn n) i) t

def centralLogs : Submodule ℝ (Vec d) where
  carrier := {y | ∀ x, G.mul x (G.exp y) = G.mul (G.exp y) x}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro x y hx hy z
    rw [G.exp_add_of_commute (hy (G.exp x)),← G.assoc, hx, G.assoc,hy,← G.assoc]
  smul_mem' := fun t _ hx x => G.central_line (hx x) t

def centerQ : Submodule ℚ (VecQ d) where
  carrier := {y | realQ y ∈ G.centralLogs}
  zero_mem' := by rw [Set.mem_ofPred_eq,realQ_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    have he : realQ (x+y) = realQ x + realQ y := by
      funext i
      simp [Cyclic.Sharp.Vertical.realQ]
    rw [Set.mem_ofPred_eq,he]
    exact G.centralLogs.add_mem hx hy
  smul_mem' := by
    intro a x hx
    have he : realQ (a • x) = (a:ℝ) • realQ x := by
      funext i
      simp [Cyclic.Sharp.Vertical.realQ]
    rw [Set.mem_ofPred_eq,he]
    exact G.centralLogs.smul_mem _ hx

lemma mem_centerQ (x : VecQ d) :
    x ∈ G.centerQ ↔ ∀ y, G.mul y (G.exp (realQ x)) = G.mul (G.exp (realQ x)) y := Iff.rfl

lemma central_centerQ : G.Central G.centerQ := by
  have h : realSpace G.centerQ ≤ G.centralLogs := realSpace_le (fun _ hx => hx)
  exact fun x _ hy => h hy x

variable {G}

lemma Central.mono (h : G.Central D) (hle : W ≤ D) : G.Central W :=
  fun x y hy => h x y (realSpace_mono hle hy)

lemma Central.ideal (h : G.Central W) : G.ideal W := G.ideal_of_central_exp h

lemma Central.add (h : G.Central W) (x : Vec d) {y : Vec d} (hy : y ∈ realSpace W) :
    G.exp (x+y) = G.mul (G.exp x) (G.exp y) := G.exp_add_of_commute (h _ _ hy)

lemma Central.le_centerQ (h : G.Central W) : W ≤ G.centerQ :=
  fun _ hx => (G.mem_centerQ _).mpr fun _ => h _ _ (realSpace_mem hx)

lemma Central.log_mem_center {x : Vec d} (h : G.Central W) (hx : G.log x ∈ realSpace W) :
    G.ofVec x ∈ Subgroup.center G.Point := by
  rw [Subgroup.mem_center_iff]
  intro y
  have he := h (G.ofVec.symm y) (G.log x) hx
  rw [G.exp_log] at he
  exact he

#print axioms central_line
#print axioms central_centerQ
#print axioms Central.ideal
end Cyclic.Orders.Nil.Model
end
