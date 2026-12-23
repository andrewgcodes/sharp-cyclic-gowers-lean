import OrdersShearDecoder

/-! Track the exponent needed for the guarded phase
through sums and products. The guard and the widths may
start with different constants. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}
open Control.Period (phase_norm)
variable {w : ZMod N → ℂ}
open ArrayLift (DyadicBound)
variable {C J : ℕ}


def phaseBits (k J C : ℕ) :=
  8 + ((C+1)*k + ((J+1)*k + (k+C*k)) + 1)

lemma phase_bits (hn : 1 ≤ n) (hr : DyadicBound n J r) (hB : DyadicBound n C B) (k : ℕ) :
    DyadicBound n (phaseBits k J C) (phaseRate k r B) := by
  have ho : DyadicBound n 0 1 := by simp [DyadicBound]
  have h₈ : DyadicBound n 8 8 := by simpa using DyadicBound.constant hn 8
  have hp := ((hr.add ho hn).pow k).mul ((DyadicBound.constant hn k).mul (hB.pow k))
  exact h₈.mul (((hB.add ho hn).pow k).add hp hn)

def jointBits (A C : ℕ) := 3+C+(phaseBits 3 (A+1) C+phaseBits 2 (A+2) C+1)+1

def decoderBits (A C : ℕ) := 1+(jointBits A C + (jointBudget A+2))

lemma joint_bits (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2) (hB : DyadicBound n C B) :
    DyadicBound n (jointBits A C) (jointRate 3 r 2 s B) := by
  have h₃ : DyadicBound n 3 3 := by simpa using DyadicBound.constant hn 3
  have hx : DyadicBound n (A+1) r :=
    DyadicBound.natural (k:=1) hn (by simpa using hr)
  have hy := DyadicBound.natural hn hs
  exact (h₃.mul hB).add ((phase_bits hn hx hB 3).add (phase_bits hn hy hB 2) hn) hn

theorem decoder_bits (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2)
    (hB : DyadicBound n C B) :
    Real.sqrt 2 * sensitivity r s B ≤ (2:ℝ)^(decoderBits A C*n) := by
  have ht : DyadicBound n 1 (Real.sqrt 2) := by
    have h₂ : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    refine ⟨by positivity, h₂.trans ?_⟩
    rw [one_mul]
    exact le_self_pow₀ (by norm_num) (by omega)
  have hd := DyadicBound.natural hn (total_bound hn hr hs)
  exact (ht.mul ((joint_bits hn hr hs hB).mul hd)).2

#print axioms phase_bits
#print axioms joint_bits
#print axioms decoder_bits

end Cyclic.Orders.Joint.Shear
end
