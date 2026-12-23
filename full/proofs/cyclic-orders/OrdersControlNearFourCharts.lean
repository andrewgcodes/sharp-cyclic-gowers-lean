import OrdersControlNearFourBudget

/-! Coordinate estimates for evaluating and repacking Newton jets. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period
variable {d e a : ℕ} {B : ℝ}

lemma Chart.encode {R : Raw e} (h : Chart R B) (hb : 4 ≤ B)
    {u : Vec d → Vec e} (hu : Bound B a u) :
    Bound B (1+a*4) (fun x => R.encode (u x)) :=
  hu.post (b := 1) (by rw [pow_one];exact h.enc) R.encode_smooth hb

lemma Chart.decode {R : Raw e} (h : Chart R B) (hb : 4 ≤ B)
    {u : Vec d → Vec e} (hu : Bound B a u) :
    Bound B (1+a*4) (fun x => R.decode (u x)) :=
  hu.post (b := 1) (by rw [pow_one];exact h.dec) R.decode_smooth hb

lemma at_time {G : Model e} (hs : G.step = 3) (hb : 4 ≤ B)
    (h : Chart (raw G) B) (n : ℕ) (hn : n ≤ 3) :
    Bound B 23 (fun x => atTime G x n) := by
  apply Bound.vec hb
  intro i
  have hi : G.w i ≤ 3 := (G.degree i).trans_eq hs
  unfold atTime value curve
  refine Bound.sum (a := 22) (z := fun (j : Fin (G.w i)) x =>
    terms G ((raw G).encode x) i j * bin j n) (fun j => ?_) hb (by omega)
  have ht := (h.encode hb (Bound.identity hb)).get (key G (some ⟨i,j⟩))
  exact ht.mul ((Bound.number hb (n := n) (by omega)).binomial le_rfl hb
    (n := j.val) (by omega)) hb

lemma pack_control {G : Model e} (hs : G.step = 3) (hb : 4 ≤ B)
    {u : Vec d → ℝ} {v : Vec d → ℝ → Vec e}
    (hu : Bound B a u) (hv : ∀ n : ℕ, n ≤ 3 → Bound B a (fun x => v x n)) :
    Bound B (a+3) (fun x => pack G (u x) (v x)) := by
  apply Bound.vec hb
  apply keys
  · change Bound B (a+3) (fun x => clock G (pack G (u x) (v x)))
    simp only [clock_pack]
    exact hu.mono hb (by omega)
  intro i j
  change Bound B (a+3) (fun x => terms G (pack G (u x) (v x)) i j)
  simp only [terms_pack]
  exact Bound.newton (f := fun x z => v x z i) (fun n hn => (hv n hn).get i) hb
    (j.isLt.le.trans ((G.degree i).trans_eq hs))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Pattern ι} {m : ℕ} [NeZero m]

lemma entry_bound (hc : Chart (P.raw m) B) (hb : 4 ≤ B)
    {u : Vec d → Vec (P.dim m)} (hu : Bound B a u) (q : Fin m) (i j : ι) :
    Bound B (1+a*4) (fun x => P.matrix m (u x) q i j) := by
  by_cases h : P.edge i j
  · simp only [P.matrix_key _ _ _ h]
    exact (hc.encode hb hu).get _
  simp only [fun x => (P.valid_matrix m (u x)).off q _ _ h]
  exact (Bound.const _ (by split <;> simp <;> linarith) hb).mono hb (by omega)

lemma coords_bound (hc : Chart (P.raw m) B) (hb : 4 ≤ B)
    {Y : Vec d → Fin m → Matrix ι ι ℝ}
    (h : ∀ q i j, Bound B a (fun x => Y x q i j)) :
    Bound B (1+a*4) (fun x => P.coords m (Y x)) := by
  exact hc.decode hb (u := fun x => P.pack m (Y x)) (Bound.vec hb fun _ => h _ _ _)

#print axioms at_time
#print axioms coords_bound
end Clock
end Cyclic.Orders.NearFour
end
