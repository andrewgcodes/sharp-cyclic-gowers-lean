import OrdersLowerFlagLine
import OrdersLowerExactFourUniform
import OrdersLowerExactFourRates
import OrdersDenomGridFlag

/-! First unify the denominators across patterns of a single edge.
Then count the possible denominators to choose one across many edges.
Neither cost involves the requested precision. -/
noncomputable section
namespace Cyclic.Orders.Flag.Local
open Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

def roles (r : ℕ) := (2^(r+2))*(r*2^r)
def accuracy (r b a : ℕ) := a + (b*roles r) + (b*3+2) + r

lemma accuracy_ok (r b a : ℕ) : 3 * ((2:ℝ)^r * eps (accuracy r b a)) *
    ((↑(2^b:ℕ):ℝ))^3 < 1 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  have h : eps (accuracy r b a) ≤ eps (b*3+2+r) :=
    eps_le (by unfold accuracy;omega)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)) (by positivity)) ?_
  rw [eps,pow_add,pow_add]
  field_simp
  norm_num

lemma accuracy_bound {q r b : ℕ} (hq : q ≤ 2^(b*roles r)) (a : ℕ) :
    q*((2:ℝ)^r * eps (accuracy r b a)) ≤ eps a := by
  have hu : (q:ℝ) ≤ (2:ℝ)^(b*roles r) := by exact_mod_cast hq
  have hv : eps (accuracy r b a) ≤ eps (a+b*roles r+r) :=
    eps_le (by unfold accuracy;omega)
  apply (mul_le_mul hu (mul_le_mul_of_nonneg_left hv (by positivity))
    (mul_nonneg (by positivity) (eps_pos _).le) (by positivity)).trans
  rw [eps,eps,pow_add,pow_add]
  field_simp
  norm_num

variable {p m d r n N : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {T : Tensor r m} {y : Fin r → Vec m}

def AllSkew (γ : Fin m → ZMod p) (χ : Fin d → ZMod p)
    (T : Tensor r m) (y : Fin r → Vec m) (u v a q : ℕ) : Prop :=
  ∀ i l x z, smallActive γ χ (eps u) l → smallActive γ χ (eps v) x →
    (∀ j, z j = y j ∨ smallActive γ χ (eps v) (z j)) →
    ∃ k : ℤ, |(q:ℝ) * skew T i l x z - k| ≤ eps a

lemma AllSkew.mono {u v u' v' a q : ℕ} (h : AllSkew γ χ T y u v a q)
    (hu : u ≤ u') (hv : v ≤ v') : AllSkew γ χ T y u' v' a q := by
  intro i l x z hl hx hz
  exact h i l x z (HallProof.small_mono hl (eps_le hu)) (HallProof.small_mono hx (eps_le hv))
    (fun j => (hz j).imp_right fun h' => HallProof.small_mono h' (eps_le hv))

variable [NeZero p] {Z : ZMod p → Vec m} {f : ZMod p → ℂ}
  {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p}

lemma single {w b a : ℕ} (hw : 2 ≤ w)
    (h : ∀ i l x z, smallActive γ χ (eps (w+accuracy r b a)) l →
      smallActive γ χ (eps w) x → (∀ j, z j = y j ∨ smallActive γ χ (eps w) (z j)) →
      DenomGrid.Near (2^b) (2^r * eps (accuracy r b a)) (skew T i l x z)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(b*roles r) ∧
      AllSkew γ χ T y (w+accuracy r b a+b) (w+b) a q := by
  obtain ⟨q,hq,hb,hh⟩ := skew_uniform (γ := γ) (χ := χ) T y
    (by positivity : 0 < 2^b) (accuracy_ok r b a)
    (eps_pos _).le (HallProof.eps_lt_half (by omega : 2 ≤ w+accuracy r b a))
    (eps_pos _).le (HallProof.eps_lt_half hw) h
  rw [← pow_mul] at hb
  simp only [HallProof.eps_div] at hh
  refine ⟨q,hq,hb,?_⟩
  intro i l x z hl hx hz
  obtain ⟨k,hk⟩ := hh i l x z hl hx hz
  exact ⟨k,hk.trans (accuracy_bound (r := r) (b := b) hb a)⟩

theorem freeze (hf : Bdd f) (hh : Packet n f γ χ Z T s E ξ) (hs : StableGrid n Z)
    (hn : 2 ≤ n) (hc : n+r+3 ≤ N) (hd : m+d ≤ 2^N) (a : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(qBits n r N * roles r) ∧ ∃ E' : X p r → Prop,
      (∀ h, E' h → E h) ∧ eps (n+1+1+qBits n r N * roles r) ≤ Cube.pr E' ∧
      ∀ h, E' h → AllSkew γ χ T (fun j => edge Z (s j) (h j))
        (outer N + accuracy r (qBits n r N) a + qBits n r N) (outer N + qBits n r N) a q := by
  obtain ⟨F,hF,hden,h⟩ := promoted hf hh hs hn hc hd
  have hw : 2 ≤ outer N := by unfold outer kBits; omega
  obtain ⟨q,hq,hb,E',hsub,hpos,ht⟩ := HallProof.freeze_nat hden
    (fun h => AllSkew γ χ T (fun j => edge Z (s j) (h j))
      (outer N + accuracy r (qBits n r N) a + qBits n r N) (outer N + qBits n r N) a)
    (fun x hx => single hw (h (accuracy r (qBits n r N) a) x hx))
  exact ⟨q,hq,hb,E',fun x hx => hF x (hsub x hx),hpos,ht⟩

#print axioms freeze
end Cyclic.Orders.Flag.Local
end
