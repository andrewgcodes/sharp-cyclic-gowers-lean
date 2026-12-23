import U3CoordDefs
import U3ControlCorrection

/-! The two real flows encoding an unrestricted linear orbit. The extra
clock at index zero ensures that even the empty product has a clock. -/
noncomputable section
namespace Cyclic.U3.Period
open Coord
set_option autoImplicit false
variable {d N : ℕ}

def flow (w : Fin d → Speed) (u : ℝ) : H d :=
  ⟨fun i => (w i).a*u,fun i => (w i).b*u,fun i => (w i).center u⟩

lemma flow_add (w : Fin d → Speed) (u v : ℝ) : flow w (u+v) = flow w u * flow w v := by
  ext i <;> simp only [flow,H.mul_s,H.mul_t,H.mul_z,Pi.add_apply,Pi.mul_apply,Speed.center] <;> ring

lemma flow_pow (w : Fin d → Speed) (u : ℝ) (n : ℕ) : flow w u ^ n = flow w (n*u) := by
  induction n with
  | zero => ext <;> simp [flow,Speed.center]
  | succ n ih => rw [pow_succ,ih,← flow_add,Nat.cast_succ,add_mul,one_mul]

lemma flow_integer {w : Fin d → Speed} (h : ∀ i, (w i).Integral) : (flow w 1).Lattice := by
  exact ⟨fun i => by simpa only [flow,mul_one] using (h i).1,
    fun i => by simpa only [flow,mul_one] using (h i).2.1, fun i => (h i).2.2⟩

def clocks (l : Fin d → ℤ) : Fin (d+1) → Speed := Fin.cases (clock 0) (fun i => clock (l i))

lemma clocks_int (l : Fin d → ℤ) (i : Fin (d+1)) : (clocks l i).Integral := by
  cases i using Fin.cases
  · exact clock_integral _
  · exact clock_integral _

lemma clocks_s (l : Fin d → ℤ) (u : ℝ) (i : Fin (d+1)) : (flow (clocks l) u).s i = u := by
  cases i using Fin.cases <;> simp [flow,clocks,clock]

def reducedZ (x : H (d+1)) (i : Fin (d+1)) : ℝ := x.z i - x.t i * ⌊x.s i⌋

def correction (q : Fin d → Correction) (x : H (d+1)) : H d :=
  ⟨fun i => (q i).a * Int.fract (x.s i.succ),fun i => (q i).b * Int.fract (x.s i.succ),
    fun i => (q i).center (Int.fract (x.s i.succ)) (reducedZ x i.succ)⟩

theorem round_flow (w : Fin d → Speed) :
    ∃ p l q, (∀ i, (p i).Integral) ∧ ∀ u ∈ Set.Ico (0:ℝ) 1,
      correction q (flow (clocks l) u) * flow p u = flow w u := by
  choose p l q hp he using fun i => split_speed (w i)
  refine ⟨p,l,q,hp,fun u hu => ?_⟩
  have hs (i : Fin d) : Int.fract ((flow (clocks l) u).s i.succ) = u :=
    (congrArg Int.fract (clocks_s l _ _)).trans (Int.fract_eq_self.mpr hu)
  have hz (i : Fin d) : reducedZ (flow (clocks l) u) i.succ = (clock (l i)).center u := by
    rw [reducedZ,clocks_s,Int.floor_eq_zero_iff.mpr hu,Int.cast_zero,mul_zero,sub_zero]
    rfl
  apply H.ext
  · funext i
    simp only [H.mul_s,correction,Pi.add_apply,hs]
    exact (he i u).1
  · funext i
    simp only [H.mul_t,correction,Pi.add_apply,hs]
    exact (he i u).2.1
  funext i
  simp only [H.mul_z,correction,Pi.add_apply,Pi.mul_apply,hs,hz]
  exact (he i u).2.2

variable [NeZero N]

def speed (N : ℕ) (g : H d) (i : Fin d) : Speed :=
  ⟨N*g.s i,N*g.t i,N*(g.z i - g.s i*g.t i/2)⟩

lemma speed_one (N : ℕ) [NeZero N] (g : H d) : flow (speed N g) (1/(N:ℝ)) = g := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i <;> simp only [flow,speed,Speed.center] <;> field_simp
  ring

lemma speed_val (g : H d) (x : ZMod N) : flow (speed N g) (x.val / (N:ℝ)) = g.orbit x := by
  rw [← mul_one_div,← flow_pow,speed_one]
  rfl

lemma flow_linear (N : ℕ) [NeZero N] {w : Fin d → Speed} (h : ∀ i, (w i).Integral) :
    H.Linear N (flow w (1/(N:ℝ))) := by
  rw [H.Linear,flow_pow,mul_one_div,div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  exact flow_integer h

lemma clock_time (x : ZMod N) : (x.val:ℝ) / N ∈ Set.Ico (0:ℝ) 1 :=
  ⟨by positivity,(div_lt_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (Nat.cast_lt.mpr x.val_lt)⟩

#print axioms round_flow
#print axioms speed_val
#print axioms flow_linear
end Cyclic.U3.Period
