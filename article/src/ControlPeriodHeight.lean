import ControlPeriodComm

/-! The clock contributes bracket coefficients of height at most two.
The other nonzero commutator entries are literally old ones. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d M K : ℕ} {G : Model d} {s r l : Slot G}

def Good (G : Model d) (M K : ℕ) (s r l : Slot G) : Prop :=
  |(H G).comm (axis (key G s) 1) (axis (key G r) 1) (key G l)| ≤ M ∧
  (G.Rationality K → Model.RatHeight K ((H G).bracket (key G s) (key G r) (key G l)))

lemma Good.swap (h : Good G M K s r l) : Good G M K r s l := by
  constructor
  · rw [comm_flip,Pi.neg_apply,abs_neg]
    exact h.1
  intro hK
  have he : (H G).bracket (key G r) (key G s) (key G l) =
      -(H G).bracket (key G s) (key G r) (key G l) := by
    rw [Model.bracket_formula,Model.bracket_formula,neg_sub]
  obtain ⟨q,hq,hn,hd⟩ := h.2 hK
  rw [he,hq]
  exact ⟨-q,by simp,by simpa using hn,by simpa using hd⟩

lemma good_zero (hK : 2 ≤ K)
    (he : ∀ x y, (H G).comm (axis (key G s) x) (axis (key G r) y) (key G l) = 0) :
    Good G M K s r l := by
  refine ⟨by simp [he],fun _ => ⟨0,by simp [Model.bracket,he],?_,?_⟩⟩ <;> simp
  all_goals omega

lemma good_pair (hM : 1 ≤ M) (hK : 2 ≤ K)
    (he : ∀ x y, (H G).comm (axis (key G s) x) (axis (key G r) y) (key G l) = -x*y) :
    Good G M K s r l := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  refine ⟨by simpa only [he,mul_one,abs_neg,abs_one] using hm,
    fun _ => ⟨-1,by simp [Model.bracket,he],?_,?_⟩⟩ <;> simp
  all_goals omega

lemma good_bin (hM : 1 ≤ M) (hK : 2 ≤ K)
    (he : ∀ x y, (H G).comm (axis (key G s) x) (axis (key G r) y) (key G l) = bin (-x)*y) :
    Good G M K s r l := by
  have hd (x : ℝ) : deriv (fun y => bin (-x)*y) 0 = bin (-x) := by simp
  have he' : deriv (fun x => bin (-x)) 0 = 1/2 := by
    have h := (hasDerivAt_id' (0 : ℝ)).neg
    have heq := ((h.mul (h.sub_const 1)).div_const 2).deriv
    simpa [bin] using heq
  refine ⟨by norm_num [he,bin];exact hM,fun _ => ⟨1/2,?_,?_,?_⟩⟩
  · simp only [Model.bracket,he,hd,he']
    norm_num
  · exact le_trans (by decide +kernel : (1/2 : ℚ).num.natAbs ≤ 2) hK
  exact le_trans (by decide +kernel : (1/2 : ℚ).den ≤ 2) hK

lemma good_old (hp : G.PresentationHeight M) (i j k : Fin d)
    (he : ∀ x y, (H G).comm (axis (key G s) x) (axis (key G r) y) (key G l) =
      G.comm (axis i x) (axis j y) k) : Good G M K s r l := by
  constructor
  · rw [he]
    exact hp i j k
  intro h
  simpa only [Model.bracket,he] using h i j k

lemma good_time (hM : 1 ≤ M) (hK : 2 ≤ K) (r l : Slot G) :
    Good G M K .T r l := by
  have he (x y : ℝ) := congrFun (comm_clock r x y) (key G l)
  simp only [pack_key] at he
  cases l with
  | T | C _ => exact good_zero hK he
  | A i =>
    cases r with
    | T | A _ =>
      apply good_zero hK
      simpa [Jet.get,clockDelta] using he
    | B j =>
      by_cases hij : i = j.val
      · apply good_pair hM hK
        simpa [Jet.get,clockDelta,axis,hij] using he
      apply good_zero hK
      simpa [Jet.get,clockDelta,axis,hij] using he
    | C j =>
      by_cases hij : i = j.val
      · apply good_bin hM hK
        simpa [Jet.get,clockDelta,axis,hij] using he
      apply good_zero hK
      simpa [Jet.get,clockDelta,axis,hij] using he
  | B i =>
    cases r with
    | T | A _ | B _ =>
      apply good_zero hK
      simpa [Jet.get,clockDelta] using he
    | C j =>
      by_cases hij : i.val = j.val
      · apply good_pair hM hK
        simpa [Jet.get,clockDelta,axis,hij] using he
      apply good_zero hK
      simpa [Jet.get,clockDelta,axis,hij] using he

lemma good_static (hK : 2 ≤ K) (hp : G.PresentationHeight M)
    (hs : s ≠ .T) (hr : r ≠ .T) (l : Slot G) : Good G M K s r l := by
  have he (x y : ℝ) := congrFun (comm_static hs hr x y) (key G l)
  simp only [pack_key] at he
  cases l with
  | T | C _ => exact good_zero hK he
  | A i =>
    by_cases h : ∃ j k, s = .A j ∧ r = .A k
    · obtain ⟨j,k,rfl,rfl⟩ := h
      apply good_old hp j k i
      simpa [Jet.get,delta] using he
    apply good_zero hK
    cases s <;> cases r <;> first | exact (h ⟨_,_,rfl,rfl⟩).elim |
      simpa [Jet.get,delta,Model.comm,Model.mul_axis] using he
  | B i =>
    by_cases h : ∃ j k, s = .B j ∧ r = .A k
    · obtain ⟨j,k,rfl,rfl⟩ := h
      apply good_old hp j k i
      have h' (x : ℝ) := err_eq_comm G (G.level_mono j.property (G.axis_level j x))
      have hz (x : Vec d) : err G 0 x = 0 := by simp [err]
      simpa [Jet.get,delta,h',hz] using he
    by_cases h' : ∃ j k, r = .B j ∧ s = .A k
    · obtain ⟨j,k,rfl,rfl⟩ := h'
      apply Good.swap
      apply good_old hp j k i
      have hu (x y : ℝ) := congrFun (comm_static hr hs x y) (key G (.B i))
      have he' (x : ℝ) := err_eq_comm G (G.level_mono j.property (G.axis_level j x))
      have hz (x : Vec d) : err G 0 x = 0 := by simp [err]
      simpa [Jet.get,delta,he',hz] using hu
    apply good_zero hK
    cases s <;> cases r <;> first | exact (h ⟨_,_,rfl,rfl⟩).elim |
      exact (h' ⟨_,_,rfl,rfl⟩).elim | simpa [Jet.get,delta,err] using he

lemma good (hM : 1 ≤ M) (hK : 2 ≤ K) (hp : G.PresentationHeight M) :
    ∀ i j k, |(H G).comm (axis i 1) (axis j 1) k| ≤ M ∧
      (G.Rationality K → Model.RatHeight K ((H G).bracket i j k)) := by
  refine all_keys G fun s => all_keys G fun r => all_keys G fun l => ?_
  by_cases hs : s = .T
  · subst s; exact good_time hM hK r l
  by_cases hr : r = .T
  · subst r; exact (good_time hM hK s l).swap
  exact good_static hK hp hs hr l

theorem presentation (hM : 1 ≤ M) (hp : G.PresentationHeight M) :
    (H G).PresentationHeight M := fun i j k => (good hM le_rfl hp i j k).1

theorem rationality (hM : 1 ≤ M) (hK : 2 ≤ K) (hp : G.PresentationHeight M)
    (h : G.Rationality K) : (H G).Rationality K :=
  fun i j k => (good hM hK hp i j k).2 h

#print axioms presentation
#print axioms rationality
end Cyclic.Control.Period
