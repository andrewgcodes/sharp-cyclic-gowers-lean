import OrdersDescentNearFourMetric

/-! Sparse sampling of one affine family of a single orbit. A factor
has all of its sites synchronized and exposes a single distance. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
open Gowers.Glue
set_option autoImplicit false
variable {r s p k m b t A N : ℕ} {U R : ℝ}

structure Factor (p k N : ℕ) where
  r : ℕ
  s : ℕ
  m : ℕ
  inst : NeZero m
  size : r ≤ N ∧ s ≤ N ∧ m ≤ N
  path : X p k → Vec ((shear r s).dim m)
  poly : ((shear r s).model m).Polynomial path

attribute [instance] Factor.inst

def Factor.dist (F : Factor p k N) (x y : X p k) : ℝ :=
  ((shear F.r F.s).model F.m).dist (F.path x) (F.path y)

lemma Factor.nonneg (F : Factor p k N) (x y : X p k) : 0 ≤ F.dist x y :=
  Nil.Model.dist_nonneg _ _ _

structure Family (p k : ℕ) where
  live : X p k →+ X p k
  base : X p k
  shift : Indices 3 →+ X p k

def Family.arg (F : Family p k) (x : X p k) (z : Indices 3) :=
  F.live x + (F.base + F.shift z)

abbrev Sites (m : ℕ) := Fin (m+1) × Nodes 3

def count (m : ℕ) := Fintype.card (Sites m)

instance (m : ℕ) : NeZero (count m) := ⟨Fintype.card_ne_zero⟩

lemma count_eq (m : ℕ) : count m = (m+1)*64 := by
  simp only [count,Sites,Nodes,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rfl

def probe (b m : ℕ) (i : Fin (count m)) : Indices 3 :=
  sites b m ((Fintype.equivFin (Sites m)).symm i)

lemma probe_eq (b m : ℕ) (u : Sites m) :
    probe b m (Fintype.equivFin (Sites m) u) = sites b m u := by
  unfold probe
  rw [Equiv.symm_apply_apply]

lemma growth_le (hR : 2 ≤ R) (h : (b:ℝ) ≤ R) : growth (3*b) ≤ R^17 := by
  have hp : 0 ≤ R := by linarith
  have he : 5 ≤ R^3 := by linarith [pow_le_pow_left₀ (by norm_num) hR 3]
  have h₄ : 3*(b:ℝ)+4 ≤ R^4 := by
    rw [show 4 = 3+1 from rfl,pow_succ]
    nlinarith
  have h₅ : 32 ≤ R^5 := by linarith [pow_le_pow_left₀ (by norm_num) hR 5]
  unfold growth
  exact (mul_le_mul h₅ (pow_le_pow_left₀ (by positivity) h₄ 3)
    (by positivity) (by positivity)).trans_eq (by ring)

def samplingPower (c : ℕ) := 5 + c*5 + 17*3 + c*5 + c*26

lemma loss {c : ℕ} (hR : 2 ≤ R) (h : (b:ℝ) ≤ R) :
    32*(R^c)^5 * growth (3*b)^3 * (R^c)^5 * (R^c)^26 ≤ R^samplingPower c := by
  have h₅ : 32 ≤ R^5 := by linarith [pow_le_pow_left₀ (by norm_num) hR 5]
  have hp : 0 ≤ R := by linarith
  have hg := growth_le hR h
  have hg' : 0 ≤ growth (3*b) := zero_le_one.trans (growth_one (by positivity))
  calc
    _ ≤ R^5 * (R^c)^5 * (R^17)^3 * (R^c)^5 * (R^c)^26 := by gcongr
    _ = _ := by simp only [samplingPower,pow_add,pow_mul]

theorem family {c : ℕ} (F : Family p k) (B : ShearHom r s) {u : X p k → Vec r}
    (hu : AffineLift u) (hB : Align.Control B (R^c))
    (hs : r ≤ N ∧ s ≤ N ∧ count m ≤ N)
    (hR : 2 ≤ R) (hb : 1 ≤ b) (hr : (b:ℝ) ≤ R) :
    ∃ W : Factor p k N, ∀ x y z, (∀ i, |real z i| ≤ (b:ℝ)^m) →
      ((shear r s).model 1).dist (B.atOne (u (F.arg x z))) (B.atOne (u (F.arg y z))) ≤
        R^samplingPower c * W.dist x y := by
  let G := (shear r s).model 1
  let v := fun i => u (F.base + F.shift (probe b m i))
  let W : Factor p k N :=
    ⟨r,s,count m,inferInstance,hs,_,Align.polynomial B v (hu.comp F.live)⟩
  let orbit := fun x z => B.atOne (u (F.arg x z))
  have hp (x) : G.Polynomial (orbit x) := by
    simpa only [orbit,Family.arg,add_assoc] using
      (B.atOne_polynomial hu).comp_add F.shift (F.live x + F.base)
  refine ⟨W,fun x y z hz => ?_⟩
  have hw (a : Sites m) :
      G.dist (orbit x (sites b m a)) (orbit y (sites b m a)) ≤ (R^c)^26 * W.dist x y := by
    let i : Fin (count m) := Fintype.equivFin (Sites m) a
    have h (w) : Nil.integral (u (F.live w) + v i - u (F.arg w (sites b m a))) := by
      dsimp only [v,i,Family.arg]
      rw [probe_eq]
      exact hu _ _
    exact hB.compare v i (h x) (h y)
  have hstep : G.StepBound ((R^c)^5) := hB.chart.stepBound
  have hxy := W.nonneg x y
  have h₀ : 0 ≤ R := by linarith
  refine (interpolate (by exact le_refl 3 : G.step ≤ 3) (hp x) (hp y) hstep hb
    (by positivity) hw z hz).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (loss hR hr) hxy

#print axioms family
end Cyclic.Orders.NearFour.Probe
end
