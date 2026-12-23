import ControlPeriod
import ControlPeriodChar

/-! Finite transfer, including the small orders, with a linear orbit and
explicit bounds for the next (resolution) step. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord Gowers
set_option autoImplicit false
variable {B d N P p : ℕ} {δ η : ℝ}

def FiniteTest (N B : ℕ) [NeZero N] (f : ZMod N → ℂ) : Prop :=
  ∃ d ≤ 1+3*B, ∃ G : Model d, G.PresentationHeight (2^B) ∧ ∃ g, G.Linear N g ∧
    ∃ F, G.Decoder 1 ((2:ℝ)^(5000*B)) F ∧ ∀ x, F (G.orbit g x) = f x

lemma pull_bits (hB : 1 ≤ B) (hd : d ≤ B) :
    (1+(2:ℝ)^B)*(1+(d:ℝ)+(↑(2^B : ℕ) : ℝ))^1249 ≤ 2^(5000*B) := by
  have hb : (2:ℝ) ≤ (2:ℝ)^B := le_self_pow₀ (by norm_num) (by omega)
  have hd' : (d:ℝ) ≤ (2:ℝ)^B := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  have h1 : 1+(2:ℝ)^B ≤ 2^(1+B) := by rw [pow_add,pow_one]; linarith
  have h2 : 1+(d:ℝ)+(2:ℝ)^B ≤ 2^(2+B) := by rw [pow_add]; linarith
  push_cast
  calc
    _ ≤ (2:ℝ)^(1+B) * (2^(2+B))^1249 :=
      mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

variable [NeZero N]

lemma pull_finite {f : ZMod p → ℂ} (hB : 1 ≤ B) (hf : Test B f)
    (t : ZMod N) (m : ℕ) : FiniteTest N B (pullTest t m f) := by
  obtain ⟨d,hd,G,hG,u,hu,F,hF,he⟩ := hf
  have hM : 1 ≤ 2^B := Nat.one_le_pow _ _ (by decide)
  obtain ⟨g,F',hg,hf',he'⟩ := pull hu hM hG hF (by positivity) t m
  refine ⟨_,(dim_bound G).trans (by omega),_,presentation hM hG,g,hg,F',
    decoder_weaken hf' (pull_bits hB hd),?_⟩
  simpa only [he] using he'

lemma char_finite (hB : 1 ≤ B) (a : ZMod N) : FiniteTest N B (chi a) :=
  ⟨1,by omega,circle,circle_height _,frequency a,frequency_linear a,angle,
    decoder_weaken angle_decoder (pow_le_pow_right₀ (by norm_num) (by omega)),angle_chi a⟩

lemma finite_transfer (hB : 1 ≤ B)
    (hprime : PrimeBound (fun p => Test (H := ZMod p) B) P (δ/1024) η)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U 4 f) :
    ∃ g, FiniteTest N B g ∧ min (δ/16) η ≤ corr f g := by
  obtain ⟨g,hg,_,hc⟩ := Gowers.transfer hprime (FiniteTest N B)
    (fun _ => char_finite hB) (fun _ _ _ _ t m _ h _ => pull_finite hB h t m.val) hf hu
  exact ⟨g,hg,hc⟩

#print axioms pull_finite
#print axioms char_finite
#print axioms finite_transfer
end Cyclic.Control.Period
