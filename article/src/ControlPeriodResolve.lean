import ControlPeriodFinite
import CoordResolution

/-! Combining transfer and resolution with full decoder normalization.
The dyadic conclusion keeps dimension and correlation losses separate. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord Gowers
open scoped BigOperators
set_option autoImplicit false
variable {N P d B n C : ℕ} {δ η : ℝ}

lemma resolution_dim (hB : 1 ≤ B) (hd : d ≤ 1+3*B) :
    (2000*(5000*B+Nat.log 2 (2+d)+1)+1)*(1+d)^3 ≤ 2^32 * B^4 := by
  have hl : 2000*(5000*B+Nat.log 2 (2+d)+1)+1 ≤ 11000000*B := by
    have := Nat.log_le_self 2 (2+d)
    omega
  have hu : 1+d ≤ 5*B := by omega
  calc
    _ ≤ 11000000*B*(5*B)^3 := Nat.mul_le_mul hl (Nat.pow_le_pow_left hu 3)
    _ = 1375000000*B^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

lemma resolution_lip (hB : 1 ≤ B) (hd : d ≤ 1+3*B) (hb : B ≤ 2^n) :
    1+(2*(1+(d:ℝ)))^800 ≤ 2^(1+(4+n)*800) := by
  have h : 2*(1+(d:ℝ)) ≤ 2^(4+n) := by
    rw [pow_add]
    exact_mod_cast (show 2*(1+d) ≤ 2^4 * 2^n by omega)
  have h1 : 1 ≤ ((2:ℝ)^(4+n))^800 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  calc
    _ ≤ 1+((2:ℝ)^(4+n))^800 := add_le_add_right (pow_le_pow_left₀ (by positivity) h _) _
    _ ≤ ((2:ℝ)^(4+n))^800+((2:ℝ)^(4+n))^800 := add_le_add_left h1 _
    _ = _ := by rw [← two_mul,← pow_mul,pow_add, pow_one]

variable [NeZero N] {f g : ZMod N → ℂ}

lemma normalized {G : Model d} {u : Vec d} {F : Vec d → ℂ} {L : ℝ}
    (hr : G.Rationality 2) (hp : G.PresentationHeight 2) (hu : G.Linear N u)
    (hF : G.Decoder 1 L F) (hl : 0 ≤ L) (he : ∀ x, F (G.orbit u x) = g x) :
    Target d ((1+L)⁻¹ * corr f g) f := by
  obtain ⟨A,K,ha,hk,hs,hdec⟩ := hF.normalize hl
  refine ⟨d,le_rfl,G,hr,hp,u,hu,_,A,K,ha,hk,hs.le,hdec,?_⟩
  have h (x : ZMod N) :
      f x * (((1+L)⁻¹ : ℝ) * F (G.orbit u x)) = ((1+L)⁻¹ : ℝ) * (f x * g x) := by
    rw [he]
    ring
  simp only [h,← Finset.mul_expect,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1+L)⁻¹),corr,le_refl]

lemma resolve_test (hB : 1 ≤ B) (hb : B ≤ 2^n) (hg : FiniteTest N B g) (f : ZMod N → ℂ) :
    Target (2^32*B^4) ((1/(2:ℝ)^(1+(4+n)*800)) * corr f g) f := by
  obtain ⟨d,hd,G,hp,u,hu,F,hF,he⟩ := hg
  have hm := Nat.one_le_pow B 2 (by decide)
  have hl : ((2^B : ℕ) : ℝ) ≤ 2^(5000*B) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨e,he',J,hr,hp',φ,F',hF',hφ⟩ := Resolution.resolve G _ _ hm hp hl F hF
  have hev (x : ZMod N) : F' (J.orbit (φ.toFun u) x) = g x := by
    rw [Model.orbit,← φ.pow,hφ]
    exact he x
  apply (normalized (f := f) hr hp' (φ.linear hu) hF' (by positivity) hev).mono
    (he'.trans (resolution_dim hB hd))
  rw [← one_div (1 + _)]
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (resolution_lip hB hd hb)) (norm_nonneg _)

/-- Thresholds may depend on n. No bound on the prime threshold enters
either cost. -/
def PrimeInput (C : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    PrimeBound (fun p => Test (H := ZMod p) (n^C)) P (1/(2:ℝ)^n) (1/(2:ℝ)^(n*C))

lemma dyadic (hprime : PrimeInput C) (hn : 2 ≤ n) (hd : 1/(2:ℝ)^n ≤ δ/1024)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U 4 f) :
    Target (2^32*(n^C)^4) (1/(2:ℝ)^(n*(801*C+3202))) f := by
  obtain ⟨P,hP⟩ := hprime n hn
  have hB : 1 ≤ n^C := Nat.one_le_pow _ _ (by omega)
  have hb : n^C ≤ 2^(n*C) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le C
  have hp : PrimeBound (fun p => Test (H := ZMod p) (n^C)) P (δ/1024) (1/(2:ℝ)^(n*C)) :=
    fun p _ h1 h2 f' hf' hu' => hP p h1 h2 f' hf' (hd.trans hu')
  obtain ⟨g,hg,hcorr⟩ := finite_transfer hB hp hf hu
  have hc : 1/(2:ℝ)^(n*(C+1)) ≤ corr f g := by
    refine le_trans (le_min ?_ ?_) hcorr
    · have he : n ≤ n*(C+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hd' : 1/(2:ℝ)^n ≤ δ/16 := by linarith [show 0 < 1/(2:ℝ)^n by positivity]
      exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)).trans hd'
    have he := Nat.mul_le_mul_left n (Nat.le_succ C)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  apply (resolve_test hB hb hg f).mono le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [one_div_mul_one_div,← pow_add]
  have he : 1+(4+n*C)*800+n*(C+1) ≤ n*(801*C+3202) := by
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)

#print axioms normalized
#print axioms resolve_test
#print axioms dyadic
end Cyclic.Control.Period
