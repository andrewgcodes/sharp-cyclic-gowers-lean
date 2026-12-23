import OrdersMetricWordLeg

/-! Four totals suffice after the shifts and the base
total have been fixed. Concatenation preserves every original
integer coefficient bound, even for unequal ranks. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open Denom.Exact (IBox)
open ScaledPair (Selection Second)
variable {q c' c'₀ O J h h' N H : ℕ} {π : Vec r →+ G}

section
def Included (A : Fin d → G) (U : Fin r → G) := ∀ e x, IBox e A x → IBox e U x

lemma left (B : Fin j → G) {A : Fin d → G} {x : G} (hx : IBox e A x) :
    IBox e (Fin.append A B) x := by
  simpa only [add_zero] using hx.append (IBox.zero B e)

theorem four {a b c d : ℕ} (A : Fin a → G) (B : Fin b → G) (C : Fin c → G)
    (D : Fin d → G) : ∃ U : Fin (a+b+c+d) → G,
      Included A U ∧ Included B U ∧ Included C U ∧ Included D U := by
  exact ⟨Fin.append (Fin.append (Fin.append A B) C) D,
    fun _ _ h => left D (left C (left B h)),fun _ _ h => left D (left C (h.right A)),
    fun _ _ h => left D (h.right _),fun _ _ h => h.right _⟩

lemma Included.scale {A : Fin d → G} {U : Fin j → G} {x : G} (h : Included A U)
    (hx : NearBox π (2^e) A e (q • x)) (hq : 1 ≤ q) (hd : q ∣ N) (hN : N ≤ 2^n) :
    Small (n+e) ⟨r,j,π,U⟩ (N • x) := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≤ 2^n := (Nat.le_mul_of_pos_left _ hq).trans hN
  rw [mul_comm,mul_smul]
  obtain ⟨y,hy,he⟩ := (hx.mul hk).mono (show (k:ℝ)*2^e ≤ 2^(n+e) by
    rw [pow_add];exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)) le_rfl
  exact ⟨y,h _ _ hy,he⟩

#print axioms four
#print axioms Included.scale
end

/-! Multiply the four total denominators only once.
This choice is valid for every corner and for every word of
the prescribed length. -/
section
variable [Fact (Nat.Prime p)] {F : ZMod p → ZMod p → G} {S : ZMod p → Prop}
    {a c B : ℕ} {P : Selection π F S q s c' L a c N B}

def atFour (x y z w v : ZMod p) := v = x ∨ v = y ∨ v = z ∨ v = w

theorem make_law (T : Second π F P h h' l O H J) (hl : 4*n ≤ l)
    (x y z w : ZMod p) :
    ∃ (d : ℕ) (U : Fin d → G) (D : ℕ), d ≤ 4*J ∧ 1 ≤ D ∧ D ≤ 2^(4*H) ∧
      LawAt n (4*H+O) (fun u => (D*P.D) • F u) (fun v => D • T.ref v)
        ⟨r,d,π,U⟩ P.Y T.i T.j T.k T.X (atFour x y z w) := by
  let D := T.mult x * T.mult y * T.mult z * T.mult w
  have hd : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (T.lo _) (T.lo _)) (T.lo _)) (T.lo _)
  have hd' : D ≤ 2^(4*H) := by
    rw [show 4*H = H+H+H+H by omega,pow_add,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (T.hi _) (T.hi _)) (T.hi _)) (T.hi _)
  obtain ⟨U,hx,hy,hz,hw⟩ := four (T.U x) (T.U y) (T.U z) (T.U w)
  have hE (v) (hv : atFour x y z w v) : Included (T.U v) U ∧ T.mult v ∣ D := by
    rcases hv with rfl|rfl|rfl|rfl
    · exact ⟨hx,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _⟩
    · exact ⟨hy,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _⟩
    · exact ⟨hz,dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩
    · exact ⟨hw,dvd_mul_left ..⟩
  refine ⟨_,U,D,by have := T.bound x;have := T.bound y;have := T.bound z;have := T.bound w;omega,
    hd,hd',?_⟩
  intro a b c ht hv i j k u hi hj hk wi wj wk wu ei ej ek
  have hw₀ := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have H₀ := T.result (a,b,c) ht i j k u hi hj hk
    (wi.trans hw₀) (wj.trans hw₀) (wk.trans hw₀) (wu.trans hw₀) ei ej ek
  obtain ⟨hsub,hdiv⟩ := hE _ hv
  have hu := hsub.scale H₀ (T.lo _) hdiv hd'
  simp only [ScaledPair.pay,Drop.total,smul_sub,smul_add,ScaledPair.eval_mul,mul_smul] at hu ⊢
  exact hu

#print axioms make_law
end

end Cyclic.Orders.Joint.MetricWord
end
