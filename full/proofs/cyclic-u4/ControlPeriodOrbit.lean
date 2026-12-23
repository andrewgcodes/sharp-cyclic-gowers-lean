import ControlPeriodReduce

/-! The suspended linear orbit, including its lattice period. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d N : ℕ} {G : Model d} {γ : ℝ → Vec d}

structure Flow (G : Model d) (γ : ℝ → Vec d) (h : ℝ → Vec (dim G)) : Prop where
  time : ∀ t, (read G (h t)).t = t
  eval : ∀ t s, (read G (h t)).value s = difference G γ t s

lemma flow_exists (hg : Regular G γ) : ∃ h, Flow G γ h := by
  choose u ht he using hg.jet
  refine ⟨fun t => pack (u t),fun t => ?_,fun t s => ?_⟩ <;> simp only [read_pack,ht,he]

namespace Flow
variable {h : ℝ → Vec (dim G)} (hf : Flow G γ h)
include hf

lemma add (t u : ℝ) : h (t+u) = (H G).mul (h t) (h u) := by
  apply ext_read G
  rw [read_mul]
  apply Jet.ext_value
  · change _ = (read G (h t)).t + (read G (h u)).t
    rw [hf.time,hf.time,hf.time]
  intro s
  rw [Jet.op_value,hf.time,hf.eval,hf.eval,hf.eval]
  simp only [difference,G.assoc,G.inv_mul_cancel,add_assoc,add_comm u t]

lemma zero : h 0 = 0 := by
  have he := congrArg ((H G).mul ((H G).inv (h 0))) (hf.add 0 0)
  simpa using he.symm

lemma pow (t : ℝ) (n : ℕ) : (H G).pow (h t) n = h (n*t) := by
  induction n with
  | zero => simp [hf.zero]
  | succ n ih =>
    rw [Model.pow_succ,ih,Nat.cast_succ,add_mul,one_mul,hf.add]

lemma grid (hi : GridIntegral γ) : integral (h 1) := by
  apply (integer_read G _).mpr
  have hv (j : ℕ) (hj : j ≤ 2) : integral ((read G (h 1)).value j) := by
    rw [hf.eval,difference,← Nat.cast_succ]
    exact G.mul_integral (hi _ (by omega)) (G.inv_integral (hi _ (by omega)))
  rw [Jet.integer_iff,hf.time]
  exact ⟨Coord.Resolution.IsZ.one,by simpa using hv 0 (by decide),
    by simpa using hv 1 (by decide),by simpa using hv 2 (by decide)⟩

variable [NeZero N]

lemma linear (hi : GridIntegral γ) : (H G).Linear N (h (1/N)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Model.Linear,hf.pow,mul_one_div,div_self hN]
  exact hf.grid hi

lemma orbit (x : ZMod N) : (H G).orbit (h (1/N)) x = h (x.val / N) := by
  rw [Model.orbit,hf.pow,mul_one_div]

end Flow

#print axioms flow_exists
#print axioms Flow.add
#print axioms Flow.linear
#print axioms Flow.orbit
end Cyclic.Control.Period
