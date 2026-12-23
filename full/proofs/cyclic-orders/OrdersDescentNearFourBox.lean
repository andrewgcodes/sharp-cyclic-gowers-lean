import OrdersDescentNearFourGrid
import OrdersCoordQuantLocal

/-! A separately cubic displacement that stays small on a box
is determined on the integer points of the box by its values on
the fixed four-point grid. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
open Finset
set_option autoImplicit false
variable {s d : ℕ} {G : Nil.Model d} {R ε : ℝ}

abbrev Indices (s : ℕ) := Fin s → ℤ

def grid (u : Nodes s) : Indices s := fun i => (u i).val

def real (z : Indices s) : Vec s := fun i => z i

lemma real_grid (u : Nodes s) : real (grid u) = nodes u := by
  ext i
  simp [real,grid,nodes]

lemma real_update (x : Indices s) (i : Fin s) (n : ℤ) :
    real (Function.update x i n) = Function.update (real x) i (n:ℝ) := by
  ext l
  by_cases h : l = i <;> simp [real,h]

lemma poly_update {p : Indices s → Vec d} (hp : G.Polynomial p)
    (x : Indices s) (i : Fin s) : G.Polynomial (fun n : ℤ => p (Function.update x i n)) := by
  let φ : ℤ →+ Indices s := {
    toFun := fun n l => if l=i then n else 0
    map_zero' := by ext; simp
    map_add' := by intro a b; ext l; by_cases h : l=i <;> simp [h] }
  have he (n : ℤ) : Function.update x i n = Function.update x i 0 + φ n := by
    ext l
    by_cases h : l = i <;> simp [h,φ]
  rw [show (fun n => p (Function.update x i n)) =
      (fun n => p (Function.update x i 0 + φ n)) from funext fun n => congrArg p (he n)]
  exact hp.comp_add φ _

def Sends (G : Nil.Model d) (p q : Indices s → Vec d)
    (P : Vec s → Vec d) (z : Indices s) : Prop :=
  G.EquivMod (G.mul (P (real z)) (p z)) (q z)

lemma box {p q : Indices s → Vec d} (hs : G.step ≤ 3)
    (hp : G.Polynomial p) (hq : G.Polynomial q)
    {P : Vec s → Vec d} (hP : Cubic P) (hR : 3 ≤ R)
    (hb : ∀ z : Indices s, (∀ i, |real z i| ≤ R) → ‖P (real z)‖ ≤ 1/16)
    (he : ∀ u, Sends G p q P (grid u))
    (z : Indices s) (hz : ∀ i, |real z i| ≤ R) : Sends G p q P z := by
  refine extend_box (fun n => (n.val:ℤ)) (fun n => |(n:ℝ)| ≤ R) ?_
    (fun _ => Sends G p q P) he ?_ z hz
  · intro n
    rw [Int.cast_natCast,Nat.abs_cast]
    exact (show (n.val:ℝ) ≤ 3 by exact_mod_cast (show n.val ≤ 3 by omega)).trans hR
  intro _ x i hx hu
  have hl := line (P:=fun t => P (Function.update (real x) i t)) hs
    (poly_update hp x i) (poly_update hq x i) (hP i (real x))
  have hsmall (n : ℕ) (hn : n < 4) :
      ‖P (Function.update (real x) i (n:ℝ))‖ ≤ 1/16 := by
    rw [← Int.cast_natCast n,← real_update]
    apply hb
    intro l
    by_cases heq : l = i
    · simp only [real,heq,Function.update_self,Int.cast_natCast,Nat.abs_cast]
      exact (show (n:ℝ) ≤ 3 by exact_mod_cast (show n ≤ 3 by omega)).trans hR
    simp only [real,Function.update_of_ne heq]
    exact hx l
  have hg := hl hsmall (fun n hn => by
    simpa only [Sends,real_update,Int.cast_natCast] using hu ⟨n,hn⟩) (x i)
  simpa only [Function.update_eq_self,show (x i:ℝ) = real x i from rfl] using! hg

def sites (B m : ℕ) (u : Fin (m+1) × Nodes s) : Indices s :=
  B^u.1.val • grid u.2

lemma real_scaled (a : ℕ) (u : Nodes s) :
    real (a • grid u) = (a:ℝ) • nodes u := by
  ext i
  simp [real,grid,nodes]

lemma large_bound {P : Vec s → Vec d} (hP : Cubic P) (hR : 3 ≤ R) (hε : 0 ≤ ε)
    {a : ℕ} (ha : 0 < a) (hb : ∀ u, ‖P (real (a • grid u))‖ ≤ ε)
    (x : Vec s) (hx : ∀ i, |x i| ≤ (a:ℝ)*R) :
    ‖P x‖ ≤ growth R ^ s * ε := by
  have hc : 0 < (a:ℝ) := by positivity
  have ht := (hP.scale a).bound hR hε (fun u => by simpa only [real_scaled] using hb u)
    ((a:ℝ)⁻¹ • x) (fun i => by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hc]
      exact (inv_mul_le_iff₀ hc).mpr (hx i))
  rwa [smul_inv_smul₀ hc.ne'] at ht

lemma diameter (G : Nil.Model d) (x y : Vec d) : G.dist x y ≤ 2 := by
  have hd (z : Vec d) : G.dist 0 z ≤ 1 := by
    obtain ⟨w,he,hw⟩ := G.fundamental z
    rw [G.dist_congr (.refl _) he]
    simpa using (G.dist_step w 0).trans hw.norm_le
  have hx := hd x
  rw [G.dist_symm] at hx
  linarith only [G.dist_triangle x 0 y,hx,hd y]

#print axioms box
end Cyclic.Orders.NearFour.Probe
end
