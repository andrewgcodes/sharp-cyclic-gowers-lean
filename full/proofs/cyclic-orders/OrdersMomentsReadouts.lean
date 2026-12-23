import OrdersMomentsWeak

/-! Propagating the polar additive estimates through the actual integer
rows, with no dependence of the exceptional set on the number of columns. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d e n : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A]

def Budget.inflate (Q : Budget A) (b : ℕ) : Budget A where
  holds n a := Q.holds (n*b) a
  zero := by rw [zero_mul]; exact Q.zero
  mono := fun h => Q.mono (Nat.mul_le_mul_right _ h)
  neg := fun h => Q.neg h
  add := by intro n m a b' ha hb; rw [add_mul]; exact Q.add ha hb

lemma Budget.zsmul (Q : Budget A) {a : A} (h : Q.holds n a) (m : ℤ) :
    Q.holds (m.natAbs*n) (m • a) := by
  cases m with
  | ofNat m => simpa using Q.nsmul h m
  | negSucc m => simpa using Q.neg (Q.nsmul h (m+1))

def polarRow (U : Fin d → (Fin e → H) → A) (w : Row d) (h : Fin e → H) :=
  ∑ j, w j • U j h

lemma polar_vanishes {U : Fin d → (Fin e → H) → A}
    (hz : ∀ j, vanishes (U j)) (w : Row d) : vanishes (polarRow U w) := by
  intro m i hi
  unfold polarRow
  exact sum_eq_zero fun j _ => by rw [hz j m i hi,smul_zero]

omit [AddCommGroup H] in
lemma polar_symm {U : Fin d → (Fin e → H) → A}
    (hs : ∀ j, symm (U j)) (w : Row d) : symm (polarRow U w) := by
  intro m r hr
  exact sum_congr rfl fun j _ => by rw [hs j m r hr]

lemma polar_defects {Q : Budget A} {U : Fin d → (Fin e → H) → A} {h : Fin e → H}
    (hU : ∀ j, localDefects Q h (U j)) {w : Row d} {b : ℕ} (hw : ∀ j, (w j).natAbs ≤ b) :
    localDefects (Q.inflate (1+d*b)) h (polarRow U w) := by
  intro m hm i s j hj
  let Δ := fun l => U l (Function.update m i (h j + ∑ t ∈ s, h t)) -
    (U l (Function.update m i (h j)) + U l (Function.update m i (∑ t ∈ s, h t)))
  have he (l) : Q.holds b (w l • Δ l) :=
    Q.mono (by simpa using hw l) (Q.zsmul (hU l m hm i s j hj) _)
  have hq := Q.sum univ (fun l => w l • Δ l) (fun l _ => he l)
  simp only [card_univ,Fintype.card_fin,Δ,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib] at hq
  exact Q.mono (show d*b ≤ 1*(1+d*b) by omega) hq

def rowCost (k e d n B : ℕ) := weakCost k e n * (1+d*rowBound e B)

theorem row_polarization {B : ℕ} {Q : Budget A} (he : 0 < e)
    {U : Fin d → (Fin e → H) → A}
    {a : Params k H → Multi k → Row d} {G : Fin k → Params k H → H → Prop}
    (ha : ∀ c α, degree α ≤ e → ∀ j, (a c α j).natAbs ≤ B)
    (hz : ∀ j, vanishes (U j)) (hs : ∀ j, symm (U j))
    {h : Fin e → H} (hU : ∀ j, localDefects Q h (U j))
    (hp : Propagated Q n (polarRow U) a G h) (w : Row d) (hw : w ∈ Rows e a G) :
    Q.holds (rowCost k e d n B) (e.factorial • polarRow U w h) := by
  let L := Q.inflate (1+d*rowBound e B)
  have hp' : Propagated L n (polarRow U) a G h := by
    intro i c t hg
    obtain ⟨tag,htag⟩ := hp i c t hg
    exact ⟨tag,fun z s => Q.mono (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+d*rowBound e B))
      (htag z s)⟩
  exact weak_rows L he hp' (fun v hv => ⟨polar_vanishes hz v,polar_symm hs v,
    polar_defects hU (rows_bound ha (G := G) ⟨v,hv⟩)⟩) w hw

#print axioms row_polarization
end Cyclic.Orders.Moments
end
