import OrdersPartnersNearFourDefs
import OrdersReturnNearFourWord

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Sharp (eps Z)
open scoped Pointwise
open Cube (pr)

theorem split_formal {H X Y : Type} [Fintype H] {d m : ℕ} {S : Finset (Z d)}
    (T : H → Z d) (r : Z d → H) (hr : ∀ x ∈ S, T (r x) = x)
    (u : H → X) (v : H → Y) {y : Z d}
    (hy : y ∈ m • (partDiff S (u ∘ r) ∪ partDiff S (v ∘ r))) :
    ∃ a b : Formal H, Formal.Valid a u ∧ Formal.Valid b v ∧ Formal.length a ≤ m ∧
      Formal.length b ≤ m ∧ Formal.eval a T + Formal.eval b T = y := by
  induction m generalizing y with
  | zero =>
    rw [zero_nsmul,Finset.mem_zero] at hy
    exact ⟨0,0,Formal.valid_zero _,Formal.valid_zero _,by simp,by simp,by simp [hy]⟩
  | succ m ih =>
    rw [succ_nsmul] at hy
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hy
    obtain ⟨a,b,ha,hb,la,lb,he⟩ := ih hx
    rcases mem_union.mp hz with h|h
    · obtain ⟨s,hs,t,ht,hst,rfl⟩ := mem_partDiff.mp h
      refine ⟨a+Formal.edge (r s) (r t),b,ha.add (Formal.valid_edge hst),hb,
        (Formal.length_add _ _).trans (by rw [Formal.length_edge];omega),by omega,?_⟩
      rw [Formal.eval_add,Formal.eval_edge,hr s hs,hr t ht,← he]
      abel
    obtain ⟨s,hs,t,ht,hst,rfl⟩ := mem_partDiff.mp h
    refine ⟨a,b+Formal.edge (r s) (r t),ha,hb.add (Formal.valid_edge hst),by omega,
      (Formal.length_add _ _).trans (by rw [Formal.length_edge];omega),?_⟩
    rw [Formal.eval_add,Formal.eval_edge,hr s hs,hr t ht,← he]
    abel

namespace Kernel
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

lemma over_fibres (p : Law Ω) (f : Ω → I) (E : Ω → Prop) (δ : ℝ)
    (he : δ + δ ≤ p.probability E) :
    ∃ Q : I → Prop, δ ≤ (p.map f).probability Q ∧
      ∀ R : I → Prop, (∀ i, R i → Q i) →
        δ * (p.map f).probability R ≤ p.probability (fun w => E w ∧ R (f w)) := by
  let q := p.map f
  let D := fun i => (p.post f i).probability E
  have h : q.avg D = p.probability E := p.avg_post f (fun _ w => if E w then 1 else 0)
  let Q := fun i => δ ≤ D i
  refine ⟨Q,?_,?_⟩
  · have hd : 0 ≤ δ ∨ δ < 0 := le_or_gt _ _
    rcases hd with hd|hd
    · have hh : q.avg D ≤ q.probability Q + δ := by
        rw [Law.probability,← q.avg_const δ,← q.avg_add]
        apply q.avg_mono
        intro i _
        split
        · exact ((p.post f i).probability_le_one E).trans (le_add_of_nonneg_right hd)
        next hn => rw [zero_add]; exact le_of_not_ge hn
      rw [h] at hh
      change δ ≤ q.probability Q
      linarith
    exact hd.le.trans (q.le_avg fun _ _ => by split <;> norm_num)
  intro R hr
  let g := fun i w => if R i then (if E w then (1:ℝ) else 0) else 0
  rw [show p.probability (fun w => E w ∧ R (f w)) =
      q.avg (fun i => (p.post f i).avg (g i)) by
        rw [p.avg_post f g]
        apply p.avg_congr
        intro i _
        by_cases hi : R (f i) <;> simp [g,hi],
    Law.probability,← Law.avg_smul]
  apply q.avg_mono
  intro i _
  by_cases hi : R i
  · simp only [hi,if_true,mul_one,g]
    exact hr i hi
  simp [hi,g]

lemma eps_mono {m n : ℕ} (h : m ≤ n) : eps n ≤ eps m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma eps_mul (m n : ℕ) : eps (m+n) = eps m * eps n := by
  simp [eps,pow_add,mul_comm]

lemma widen {G : Type} [AddCommGroup G] [DecidableEq G] {s : Finset G} (hs : 0 ∈ s)
    {i j : ℕ} (h : i ≤ j) {x : G} (hx : x ∈ i • s) : x ∈ j • s := by
  induction h with
  | refl => exact hx
  | step _ ih => rw [succ_nsmul,← add_zero x]; exact add_mem_add ih hs

lemma joint_uniform [Nonempty Ω] [Nonempty I] [Nonempty J] (f : Ω → I × J)
    (h : ∀ P : I × J → Prop, pr (fun w => P (f w)) = pr P) :
    (Law.unif Ω).map f = (Law.unif I).prod (Law.unif J) := by
  have h' : (Law.unif Ω).map f = Law.unif (I × J) := by
    ext y
    rw [← Law.avg_ite]
    have e := h (fun x => x=y)
    simp only [pr,Law.probability] at e
    have hh := (Law.unif (I × J)).avg_ite (fun x => x) y
    rw [Law.map_id] at hh
    exact e.trans hh
  rw [h']
  ext ⟨a,b⟩
  rw [Law.prod_mass]
  simp [Law.unif,Fintype.card_prod,mul_comm]

end Kernel

#print axioms split_formal
end Cyclic.Orders.NearFour
end
