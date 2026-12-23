import OrdersRectMetricSplit
import OrdersRectCommon

/-! Control of one partner change after the projection. The discrepancy
is evaluated only on the second summand, a short combination of actual
rows. Neither of the two unrestricted readouts acts on a cost error. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Records Coefficients Short
open Cube (values pr pr_mono)
open scoped Classical
set_option autoImplicit false

variable {H I J X V Z W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]
  {d e n r L l t : ℕ}

def colCost (L : ℕ) := 4*L+3
def rowCost (L : ℕ) := splitBits (L+L+1) + colCost L
def evalCost (L : ℕ) := (rowCost L)^5

lemma col_ge (L : ℕ) : L ≤ colCost L := by unfold colCost; omega
lemma row_ge (L : ℕ) : L ≤ rowCost L := (col_ge _).trans (Nat.le_add_left _ _)
lemma eval_ge (L : ℕ) : L ≤ evalCost L :=
  (row_ge L).trans (Nat.le_self_pow (by decide) _)

def Target (C : Balls V) (t L n : ℕ) {k : ℕ} (P : Fin k → V)
    (F : Row r H (H → V)) :=
  ∃ g : Row r H (H → V), D r n g ∧ ∀ z y, Near C t L P (F z y - g z y)

def Test (C : Balls V) (t L n : ℕ) (a : Trial X I J (Q d) Z W)
    (G : H → Row r H (Q d)) (x : X) :=
  ∀ {k : ℕ} (P : Fin k → V) (M N : Q d →ₗ[ℚ] V),
    (a.fst x).ker ≤ M.ker → (a.snd x).ker ≤ N.ker →
    (∀ i, Near C t (colCost L) P ((M-N) (Pi.single i 1))) →
    Target C t (evalCost L) (n+n) P (fun z y => M (G y z))

def Cover (C : Balls V) (t L n : ℕ) (a : Trial X I J (Q d) Z W)
    (R : Forms (Q e)) (U : Q e →ₗ[ℚ] Row r H (Q d)) (x : X) :=
  ∀ Y : H → Q e, (∀ y, Y y ∈ R.dualCoannihilator) →
    (∀ y, SmallVec (2^(L+L+1)) (Y y)) → Test C t L n a (fun y => U (Y y)) x

lemma Cover.mono {C : Balls V} {a : Trial X I J (Q d) Z W} {R R' : Forms (Q e)}
    {U : Q e →ₗ[ℚ] Row r H (Q d)} {x : X}
    (h : Cover C t L n a R U x) (hr : R ≤ R') : Cover C t L n a R' U x := by
  intro Y hY
  exact h Y (fun y => (Submodule.mem_dualCoannihilator _).mpr fun φ hp =>
    (Submodule.mem_dualCoannihilator _).mp (hY y) φ (hr hp))

variable [Fintype H] [Nonempty H]
omit [Nonempty H] in
lemma tag (F : H → Row r H (Q d)) (C : Q d →ₗ[ℚ] Z) (n : ℕ) (V : Type)
    [AddCommGroup V] [Module ℚ V] :
    ∃ k : H → Idx n, BottomErr r n (fun x z => C (F x z)) →
      ∀ G : H → Row r H (Q d), (∀ x, G x ∈ fibres F k) →
      ∀ M : Q d →ₗ[ℚ] V, C.ker ≤ M.ker → D r n (fun z y => M (G y z)) := by
  by_cases h : BottomErr r n (fun x z => C (F x z))
  · obtain ⟨P,k,hP⟩ := h
    exact ⟨k,fun _ => on_fibres hP⟩
  exact ⟨fun _ => ⟨0,by positivity⟩,fun hh => (h hh).elim⟩

variable [Fintype I] [Fintype J] [Fintype X] [Nonempty I] [Nonempty J] [Nonempty X]
omit [Nonempty H] in
lemma step [AddCommGroup H] {C : Balls V} (hC : Lift.Stable C) (t : ℕ)
    (a : Trial X I J (Q d) Z W) {F : H → Row r H (Q d)} {Y : H → Q e}
    (U : Q e →ₗ[ℚ] Row r H (Q d)) (hF : ∀ x, F x = U (Y x))
    (hY : Regular n Y) (hn : 1 ≤ n) (hL : 2 ≤ L) (hd : d ≤ L) (he : e ≤ L)
    (hy : ∀ x, SmallVec (2^L) (Y x)) (hf : ∀ i z, SmallVec (2^L) (F i z))
    (hl : n ≤ l) {E : X → Prop} (hp : eps l ≤ pr E)
    (h : ∀ x, E x → BottomErr r n (fun y z => a.stack x (F y z))) :
    ∃ R : Forms (Q e), rangeSize (values Y) R ≤ (2:ℝ)^(cost*l) ∧
      eps (cost*l) ≤ pr (fun x => E x ∧ Cover C t L n a R U x) := by
  choose k hk using fun i => tag F (a.left i) n V
  choose j hj using fun i => tag F (a.right i) n V
  have h₂ : (2:ℝ)^n ≤ 2^l := pow_le_pow_right₀ (by norm_num) hl
  obtain ⟨R,hR,hp'⟩ := observe Y (hn.trans hl) (hY.mono hl)
    (fun i => (fibres Y (k i)).dualAnnihilator)
    (fun i => (fibres Y (j i)).dualAnnihilator)
    (fun i => (fibres_small Y (k i)).trans h₂) (fun i => (fibres_small Y (j i)).trans h₂) a.e E hp
  refine ⟨R,hR,hp'.trans (pr_mono ?_)⟩
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  intro G hG hs b P M N hm hn' hb
  let S := fibres Y (k (a.e x).1) ⊔ fibres Y (j (a.e x).2)
  have hi (y : H) : G y ∈ S := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S)]
    unfold S
    rw [Submodule.dualAnnihilator_sup_eq,Submodule.mem_dualCoannihilator]
    exact fun φ hφ => (Submodule.mem_dualCoannihilator _).mp (hG y) φ (hx' hφ)
  choose A B hsum hA hB hB' using fun y => split_fibres hL he hy hf U hF (hi y) (hs y)
  have e₁ := hk (a.e x).1 ((h x hx).map (LinearMap.fst ℚ Z W)) A hA M hm
  have e₂ := hj (a.e x).2 ((h x hx).map (LinearMap.snd ℚ Z W)) B hB N hn'
  refine ⟨_,e₁.add e₂,fun z y => ?_⟩
  change Near _ _ _ _ (M (U (G y) z) - (M (A y z) + N (B y z)))
  rw [hsum y,Pi.add_apply,map_add,add_sub_add_left_eq_sub]
  exact Near.eval hC (hL.trans (row_ge L)) (hd.trans (row_ge L)) (M-N)
    (fun i => (hb i).mono (Nat.le_add_left _ _)) ((hB' y z).bits_mono (Nat.le_add_right _ _))

#print axioms step
end Cyclic.Orders.Rect.Metric
end
