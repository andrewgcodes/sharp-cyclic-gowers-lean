import OrdersDropMetricAnchor
import OrdersDropMetricUnary
import OrdersOrderedMetricShort

noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
open Counting

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r n d e b L t : ℕ} {B : Balls V} {A : Finset V} {F : H → Tab m r H V}
  {P : Fin e → V} {T : Tab m r H (X d)} {S : H → Prop} {M : H → Mat d V}

lemma data (hn : 2 ≤ n) (h : Eq5 B A t n L F P T S M) :
    Nonempty (Data (combined B t L P) n n T S M) := by
  obtain ⟨G,hG⟩ := h.palette
  choose k hk using hG
  have hm : ∀ x, Thick B t (RBox L P) x → (combined B t L P).near n x :=
    fun _ hx => (combined B t L P).mono (by omega) (to_combined hx)
  exact ⟨⟨F,G,k,fun a b => (hk a b).mono le_rfl hm,fun a ha => (h.fit a ha).mono le_rfl hm⟩⟩

omit [Fintype H] [AddCommGroup H] in
lemma column_sum (hc : ∀ a, Columns L A (M a)) (w : Trio H) :
    Columns (3*L+2) A (sumMap M w) := by
  intro i
  exact (((hc w.1 i).add (hc w.2.1 i)).add (hc w.2.2 i)).mono (by omega)

open Network.Compare (Frequent Fibre coupled choose_shift)

lemma all_fibres (hB : Short.Lift.Stable B) (hb : 2 ≤ b) (hd : d ≤ b)
    (h : Eq5 B A t n L F P T S M) (E : Trio H → Prop) (q : ℕ) :
    ∃ W : H → Fin (width e d) → V, (∀ u i, Uses (3*L+2) A (W u i)) ∧
      Frequent (fun w w' => Pass B q b P (W (total w)) (sumMap M w) (sumMap M w')) E := by
  have aux (s : H) := fibre hB hb hd (fun w : Fibre E s => sumMap M w.val)
    (fun i => (h.sources i).mono (show L ≤ 3*L+2 by omega)) (fun w => column_sum h.cols w.val) q
  choose W hw he using aux
  refine ⟨W,hw,fun u => (he u).trans (num_mono ?_)⟩
  intro p hp
  dsimp only
  rw [show total p.1.val = u from p.1.property.2]
  exact hp

lemma frozen (hB : Short.Lift.Stable B) (hn : 2 ≤ n) (hb : 2 ≤ b) (hd : d ≤ b)
    (h : Eq5 B A t n L F P T S M) (q : ℕ) :
    ∃ (W : H → Fin (width e d) → V) (Q : Trio H → Prop) (j : H × H)
      (f g k : H → Mat d V),
      (∀ u i, Uses (3*L+2) A (W u i)) ∧ eps (18*n) ≤ pr Q ∧
      (∀ w, Q w → S w.1 ∧ S w.2.1 ∧ S w.2.2) ∧
      (∀ a, Cost (combined B t L P) m r (16*n) (readout T (f a))) ∧
      (∀ a, Cost (combined B t L P) m r (16*n) (readout T (g a))) ∧
      (∀ a, Cost (combined B t L P) m r (16*n) (readout T (k a))) ∧
      ∀ w, Q w → sumMap M w - sumMap M (move w j) = f w.1 + g w.2.1 + k w.2.2 ∧
        Pass B q b P (W (total w)) (sumMap M w) (sumMap M (move w j)) := by
  obtain ⟨D⟩ := data hn h
  obtain ⟨i,hi⟩ := D.popular h.pop
  obtain ⟨W,hW,hf⟩ := all_fibres hB hb hd h (D.good i) q
  have hk : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
  have hp : 1/((2:ℝ)^n)^7 ≤ pr (D.good i) := by
    rw [←pow_mul]
    exact (emono (show 3*n+2*n ≤ n*7 by omega)).trans hi
  let G := fun w w' => Pass B q b P (W (total w)) (sumMap M w) (sumMap M w')
  obtain ⟨j,hj⟩ := choose_shift G hk hp hf
  rw [←pow_mul] at hj
  have hc : Fintype.card (Ordered.Idx n × Ordered.Idx n × Ordered.Idx n) ≤ 2^(3*n) := by
    simp only [Ordered.Idx,Fintype.card_prod,Fintype.card_fin]
    rw [show 3*n=n+(n+n) by omega,pow_add,pow_add]
  obtain ⟨y,hy⟩ := freeze (k:=n*15) (coupled G (D.good i) j) (D.tag j) hc hj
  let Q := fun w => coupled G (D.good i) j w ∧ D.tag j w = y
  obtain ⟨w₀,h₀⟩ := pr_exists ((epos _).trans_le hy)
  obtain ⟨f,g,k,hf',hg,hk',he⟩ := D.unary i Q w₀ h₀ j
    (fun _ hw => ⟨hw.1.1,hw.1.2.1,hw.2.trans h₀.2.symm⟩)
  rw [show 6*n+10*n = 16*n by omega] at hf' hg hk'
  exact ⟨W,Q,j,f,g,k,hW,(emono (by omega)).trans hy,fun _ hw => hw.1.1.1,
    hf',hg,hk',fun w hw => ⟨he w hw,hw.1.2.2⟩⟩

end Cyclic.Orders.Drop.Metric
end
