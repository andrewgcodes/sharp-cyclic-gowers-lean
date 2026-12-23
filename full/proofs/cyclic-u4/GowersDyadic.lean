import GowersScale

/-! Uniform quantitative gluing from the finite geometric inputs. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {T : Family} {D : Geometry}
def bit (n : ℕ) := 1/(2:ℝ)^n

def Dyadic (T : Family) (A B : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p d : ℕ} [NeZero p], P ≤ p → Nat.Prime p →
    1 ≤ d → d ≤ 2 → ∀ {f : ZMod p → ℝ}, unit f →
    bit n ≤ energy (S (d := d+1) f) →
    ∃ F, RealTest T (n^B) F ∧ unit F ∧ bit (n*A) ≤ ip (S (d := d+1) f) F

theorem rate_bit (n a : ℕ) : rate ((2:ℝ)^n) a = bit (n*a) := by
  rw [rate,bit,pow_mul]

theorem dyadic (h : GeometryInput D T) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ Dyadic T A B := by
  obtain ⟨C,c,P,hD⟩ := h.descriptor
  let b := c + errorExp C + 1
  let b' := b*15 + 5
  refine ⟨outExp C,b'*30,by unfold outExp; omega,by unfold b'; omega,?_⟩
  intro n hn
  let K := (2:ℝ)^n
  have hK : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  obtain ⟨P',hP'⟩ := exists_nat_gt (threshold K C)
  refine ⟨max (P n + 1) P', ?_⟩
  intro p d _ hp hprime hd hd' f hf hs
  obtain ⟨h1,h2⟩ := max_le_iff.mp hp
  have hsize : threshold K C ≤ p := hP'.le.trans (Nat.cast_le.mpr h2)
  let u := n^b
  let j := u^15
  let v := n^b'
  let a := n*errorExp C
  have hu : n^c ≤ u ∧ a+1 ≤ u ∧ 2 ≤ u := scale_first hn c (errorExp C)
  have hv : u ≤ j ∧ 32*j ≤ v ∧ 2 ≤ j :=
    scale_second (c := b) hn (by unfold b; omega)
  have he : rate K (errorExp C) = 1/(2:ℝ)^a := rate_bit n (errorExp C)
  have hpart : Partitions (p := p) (k := d+1) (D u)
      (rate K (errorExp C)/2) (2^j) (2^j) := by
    apply h.partitions hu.2.2
    rw [he, ← div_mul_eq_div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (two_pow_real hu.2.1)
  have hdesc : Descriptor p d K C (D u) :=
    descriptor_mono (hD hn hd' hprime h1) (fun _ hh => h.mono hh hu.1)
  have hsetup : Setup p d (D u) K C (2^j) (2^j) :=
    ⟨hK,one_le_pow₀ (by norm_num),by positivity,hd,hd',hsize,hdesc,hpart⟩
  have hw : 4 / (regularizer K C (2^j)^2 * count (8*j+11)) ≤
      (rate K (errorExp C)/3)^2 := by
    rw [regularizer,he]
    exact scale_width (by omega)
  let L' := readoutLip (2^j) (2^j) (regularizer K C (2^j))
  have hl : L' ≤ 2^v := by
    unfold L' regularizer
    rw [he]
    exact (scale_lip (show a ≤ j by omega)).trans (two_pow_real (by omega))
  have hr : Realizes (p := p) (d := d) (D u) (8*j+11) L' (RealTest T (v^30)) :=
    realizes_mono (h.realizes (by omega : 2 ≤ v) (by omega) (by omega)
      (setup_lip_nn hK C j) hl) (fun _ hh => h.mono hh (by omega))
  have h0 : rate K 1 ≤ energy (S (d := d+1) f) := by simpa [rate,K,bit] using hs
  obtain ⟨F,hF,hb,hc⟩ := glue hsetup (by omega : 0 < 8*j+11) hw hr hf h0
  rw [pow_mul n b' 30]
  exact ⟨F,hF,hb,by rwa [rate_bit] at hc⟩

#print axioms dyadic
end Cyclic.Gowers.Glue
