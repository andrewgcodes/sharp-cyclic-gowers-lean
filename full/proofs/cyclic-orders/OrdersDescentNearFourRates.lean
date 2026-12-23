import OrdersDescentNearFourTree

/-! The logarithm of the sample count is paid in blocks of t^b
bits. All estimates for the decoder use only one such block. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
open Gowers.Glue (X DistFn)
set_option autoImplicit false
variable {A b c p k t r s n C : ℕ}

def ambient (A : ℕ) := (A+2)*8
def threshold (A c : ℕ) := A + ambient A * samplingPower c + (A+1)*64

lemma shape (hb : 1 ≤ b) (ht : 2 ≤ t) :
    A*t^(b+1) ≤ 2^((A+2)*t^b) := by
  have hl : t ≤ t^b := Nat.le_self_pow (by omega) t
  have h₁ : A ≤ A*t^b := Nat.le_mul_of_pos_right _ (by omega)
  rw [pow_succ]
  refine (Nat.mul_le_mul (show A ≤ 2^A from Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul (show t^b ≤ 2^(t^b) from Nat.lt_two_pow_self.le)
      (hl.trans Nat.lt_two_pow_self.le))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul]
  omega

lemma size_one (hn : 2 ≤ n) (hr : r ≤ n) (hs : s ≤ n) :
    (shear r s).dim 1 ≤ n^8 ∧ Fintype.card (Letter r s) ≤ n^8 := by
  have hq : 39*n^2 ≤ n^8 := by
    rw [show 8 = 6+2 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 39 ≤ 2^6).trans (Nat.pow_le_pow_left hn 6))
  have hs' : r+s+1 ≤ 3*n := by omega
  constructor
  · refine (shear_dim r s 1).trans ((Nat.add_le_add
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hs' 2)) (Nat.mul_le_mul_left 1 hs')).trans
        (le_trans ?_ hq))
    nlinarith
  rw [Letter.card]
  exact le_trans (by nlinarith [Nat.mul_le_mul hr hr]) hq

lemma size_real (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hr : r ≤ A*t^(b+1)) (hs : s ≤ A*t^(b+1)) :
    let R := (2:ℝ)^(ambient A * t^b)
    2 ≤ R ∧ ((shear r s).dim 1:ℝ) ≤ R ∧ (Fintype.card (Letter r s):ℝ) ≤ R ∧
      ((2^(t^b):ℕ):ℝ) ≤ R := by
  have ht' : t ≤ t^b := Nat.le_self_pow (by omega) t
  have h₁ : 2 ≤ 2^((A+2)*t^b) :=
    Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))) _
  have ha : A*t^(b+1) ≤ 2^((A+2)*t^b) := shape hb ht
  obtain ⟨hd,hi⟩ := size_one h₁ (hr.trans ha) (hs.trans ha)
  have he : (2^((A+2)*t^b))^8 = (2:ℕ)^(ambient A*t^b) := by
    rw [← pow_mul,ambient,mul_right_comm]
  rw [he] at hd hi
  have hl : 2^(t^b) ≤ (2:ℕ)^(ambient A*t^b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by unfold ambient; omega))
  have hh := (Nat.le_self_pow (by omega : t^b ≠ 0) 2).trans hl
  exact ⟨by exact_mod_cast hh,by exact_mod_cast hd,by exact_mod_cast hi,by exact_mod_cast hl⟩

lemma lengths (A b t : ℕ) : (2^(t^b))^(A*t^(b+1)) = (2:ℕ)^(A*t^(2*b+1)) := by
  rw [← pow_mul, mul_left_comm,← pow_add,show b+(b+1) = 2*b+1 by omega]

lemma sites_count (ht : 2 ≤ t) (hC : (A+1)*64 ≤ C) :
    count (A*t^(b+1)) ≤ C*t^(b+1) := by
  rw [count_eq]
  have hh : 1 ≤ t^(b+1) := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (A*t^(b+1)+t^(b+1))*64 := Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _)
    _ = ((A+1)*64)*t^(b+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hC

lemma covers (hc : ∀ {r s : ℕ} (B : ShearHom r s) {R : ℝ},
      2 ≤ R → ((shear r s).dim 1:ℝ) ≤ R → (Fintype.card (Letter r s):ℝ) ≤ R →
      Align.Control B (R^c))
    (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hC : (A+1)*64 ≤ C) (ρ : DistFn p k) (hρ : D b t A ρ) :
    Covers (C*t^(b+1)) (2^(A*t^(2*b+1))) (((2:ℝ)^(ambient A*t^b))^samplingPower c) ρ := by
  obtain ⟨r,s,hr,hs,B,u,hu,he⟩ := hρ
  obtain ⟨hR,hd,hi,hb'⟩ := size_real hb ht hr hs
  have hl := Nat.mul_le_mul_right (t^(b+1)) (by omega : A ≤ C)
  intro F
  obtain ⟨W,hw⟩ := family F B hu (hc B hR hd hi)
    ⟨hr.trans hl,hs.trans hl,sites_count ht hC⟩ hR Nat.one_le_two_pow hb'
  refine ⟨W,fun x y z hz => ?_⟩
  rw [he]
  apply hw
  simpa only [InRange,← lengths,Nat.cast_pow,Nat.cast_ofNat] using hz

#print axioms covers
end Cyclic.Orders.NearFour.Probe
end
