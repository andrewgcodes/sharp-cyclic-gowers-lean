import NetworkCompareProjection
import ShortAnchors

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

variable {W : Fin k → V} {T : H → Vec d}
variable [Module ℚ V] {P : H → Map d V}
variable {p q r s : H → V}

theorem fibre_transfer (hn : 2 ≤ n) (hd : d ≤ n) (P : H → Map d V)
    (W : Fin k → V) (E : Triple H → Prop) (s : H) :
    ∃ U : Fin (k + 20*(d+1)*d) → V, (∀ v M, Box M W v → Box M U v) ∧
      1/2 * size (Fibre E s)^2 ≤ num (fun p : Fibre E s × Fibre E s =>
        Transfer n W U (sumMap P p.1) (sumMap P p.2)) := by
  let L := fun t : Fibre E s => sumMap P t.val
  have hbit := ((le_form n).trans (form_test n)).trans (test_anchor n)
  by_cases h : Nonempty (Fibre E s)
  · obtain ⟨U,hw,hu⟩ := Short.anchors (hn.trans hbit) (hd.trans hbit) L L W
    refine ⟨U,hw,?_⟩
    have he : 1/2 ≤ pr (fun p : Fibre E s × Fibre E s =>
        Transfer n W U (sumMap P p.1) (sumMap P p.2)) := by
      apply le_trans (show (1:ℝ)/2 ≤ 9/10 by norm_num)
      apply hu.trans
      exact Cube.pr_mono (fun _ hg z hz => hg z z hz hz)
    rw [Cube.le_pr,size_prod,← sq] at he
    exact he
  · obtain ⟨U,hw,_⟩ := Short.Anchor.concatenate L W ∅ (by simp)
    have hs : size (Fibre E s) = 0 := by
      let : IsEmpty (Fibre E s) := not_nonempty_iff.mp h
      simp [size]
    refine ⟨U,hw,?_⟩
    rw [hs,zero_pow (by decide),mul_zero]
    exact num_nonneg _

theorem simultaneous (hn : 2 ≤ n) (hd : d ≤ n) (P : H → Map d V)
    (W : Fin k → V) (E : Triple H → Prop) :
    ∃ U : H → Fin (k + 20*(d+1)*d) → V, (∀ s v M, Box M W v → Box M (U s) v) ∧
      Frequent (fun t t' => Transfer n W (U (total t)) (sumMap P t) (sumMap P t')) E := by
  choose U hw hu using fibre_transfer hn hd P W E
  refine ⟨U,hw,?_⟩
  intro s
  apply (hu s).trans
  apply num_mono
  intro p hp
  dsimp only
  rw [p.1.property.2]
  exact hp

theorem compare_pairs (hn : 2 ≤ n) (hd : d ≤ n) (hk : 2 ≤ K)
    (hF : len F ≤ K) (ha : Available K B F) (hS : size H / K ≤ num S)
    (P : H → Map d V) (W : Fin k → V) :
    ∃ (U : H → Fin (k + 20*(d+1)*d) → V) (E : Triple H → Prop)
      (u : H × H) (p q r s p' q' r' : H → V),
      (∀ s v M, Box M W v → Box M (U s) v) ∧ 1/K^18 ≤ pr E ∧
      (∀ t, E t → Frame K B S p q r s t) ∧
      (∀ t, E t → Frame K B S p q r s (shift u t)) ∧
      (∀ t, E t → Shifts K B u p' q' r' t) ∧
      ∀ t, E t → Transfer n W (U (total t)) (sumMap P t) (sumMap P (shift u t)) := by
  obtain ⟨p,q,r,s,h⟩ := fix_frame hk hF ha hS
  let E := Frame K B S p q r s
  obtain ⟨U,hw,hu⟩ := simultaneous hn hd P W E
  let G := fun t t' => Transfer n W (U (total t)) (sumMap P t) (sumMap P t')
  obtain ⟨u,ht⟩ := choose_shift G hk h hu
  obtain ⟨p',q',r',he⟩ := fix_shifts hk hF ha u ht
  exact ⟨U,fun t => coupled G E u t ∧ Shifts K B u p' q' r' t,u,p,q,r,s,p',q',r',
    hw,he,fun _ ht => ht.1.1,fun _ ht => ht.1.2.1,fun _ ht => ht.2,fun _ ht => ht.1.2.2⟩

#print axioms simultaneous
#print axioms compare_pairs

end Compare
end Cyclic.Network
end
