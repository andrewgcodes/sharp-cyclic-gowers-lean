import CoordResolutionDyadic
import Control
import Mathlib.Tactic.GCongr

/-!
# Trading resolution for dimension
Here L bounds the base-two bit lengths of both the input height and the
Lipschitz seminorm. The target Lipschitz bound depends only on dimension.
The explicit constants are deliberately generous.
-/
noncomputable section
namespace Cyclic.Coord
set_option autoImplicit false
open scoped BigOperators
variable {d : ℕ}

lemma Model.Control.mono {G : Model d} {M M' : ℝ} (h : G.Control M) (he : M ≤ M') :
    G.Control M' := by
  refine ⟨h.one.trans he,?_,?_,?_,?_⟩
  · intro R hr x y hx hy
    exact (h.mul R hr x y hx hy).trans
      (mul_le_mul_of_nonneg_right he (by have := zero_lt_one.trans_le hr; positivity))
  · intro R hr x hx
    exact (h.inv R hr x hx).trans
      (mul_le_mul_of_nonneg_right he (by have := zero_lt_one.trans_le hr; positivity))
  · intro R hr x y x' y' hx hy hx' hy'
    exact (h.mul_sub R hr x y x' y' hx hy hx' hy').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (by positivity))
  · intro R hr x x' hx hx'
    exact (h.inv_sub R hr x x' hx hx').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (norm_nonneg _))

lemma Model.Decoder.mono {G : Model d} {A B L R : ℝ} {F : Vec d → ℂ}
    (h : G.Decoder A L F) (ha : A ≤ B) (hl : L ≤ R) : G.Decoder B R F :=
  ⟨fun x => (h.1 x).trans ha,fun x y => (h.2 x y).trans
    (mul_le_mul_of_nonneg_right hl (G.dist_nonneg x y))⟩

namespace Resolution

def bits (d L : ℕ) := L + Nat.log 2 (2+d) + 1
def copies (d L : ℕ) := 2000 * bits d L + 1
def lip (d : ℕ) := (2 * (1 + (d : ℝ)))^800

lemma vcontrol (d : ℕ) : (V d).Control ((2+(d:ℝ))^72) := by
  apply (Control.control_explicit _ (V d) 2 (by decide) (heights d 1).2).mono
  have h : (dim d 1 : ℝ) ≤ (1+(d:ℝ))^3 := by
    exact_mod_cast (by simpa using dim_bound d 1 : dim d 1 ≤ (1+d)^3)
  rw [show (72 : ℕ) = 3*24 by decide,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d,sq_nonneg (d : ℝ)]

lemma cost_le {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    cost X Y ≤ 2^37 * X^17 * Y^4 := by
  have hx := zero_lt_one.trans_le hX
  have hy := zero_lt_one.trans_le hY
  have hsq : X^4 + 1 ≤ 2 * X^4 := by linarith [one_le_pow₀ (n := 4) hX]
  have h1 : 1+4*X*(X^4+1)^2 ≤ 2^5 * X^9 := by
    calc
      _ ≤ 1 + 4*X*(2*X^4)^2 := by gcongr
      _ ≤ _ := by linarith [one_le_pow₀ (n := 9) hX]
  unfold cost
  exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Y^4*(16*X)^8)).trans_eq (by ring)

lemma cost_bits {B X Y R : ℝ} (hB : 2 ≤ B)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hR : 0 ≤ R)
    (hx : X ≤ B^48) (hy : Y ≤ B^72) (hr : R ≤ B^2) :
    cost X Y * R * Y^4 ≤ B^2000 := by
  have hX' := zero_lt_one.trans_le hX
  have hY' := zero_lt_one.trans_le hY
  have hb : 1 ≤ B := by linarith
  have hb' : 0 < B := by linarith
  calc
    _ ≤ (2^37 * X^17 * Y^4) * R * Y^4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_le hX hY) hR)
        (by positivity)
    _ ≤ (B^37 * (B^48)^17 * (B^72)^4) * B^2 * (B^72)^4 := by gcongr
    _ = B^1431 := by ring
    _ ≤ _ := pow_le_pow_right₀ hb (by decide)

lemma sufficient (d M L : ℕ) (hbits : (M:ℝ) ≤ 2^L) :
    cost ((1+(d:ℝ)+M)^24) ((2+(d:ℝ))^72) * ((1+(d:ℝ)) * 2^L) *
      ((2+(d:ℝ))^72)^4 ≤ 2^(2000 * bits d L) := by
  let B : ℝ := 2^bits d L
  have hd : 2 + (d:ℝ) ≤ B := by
    have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+d)
    have hk : (Nat.log 2 (2+d)).succ ≤ bits d L := by unfold bits; omega
    unfold B
    exact_mod_cast he.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hB : 2 ≤ B := by linarith
  have hL : (2:ℝ)^L ≤ B := pow_le_pow_right₀ (by norm_num) (by unfold bits; omega)
  have hx : (1+(d:ℝ)+M)^24 ≤ B^48 := by
    rw [show (48:ℕ) = 2*24 by decide,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [hbits.trans hL]
  have h1 : 1 ≤ (1+(d:ℝ)+M)^24 := one_le_pow₀ ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans (le_add_of_nonneg_right (Nat.cast_nonneg M)))
  have h2 : 1 ≤ (2+(d:ℝ))^72 := one_le_pow₀ (by exact le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right (Nat.cast_nonneg d)))
  have hr : (1+(d:ℝ))*2^L ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [hd]) hL (by positivity) (by linarith only [hB])
  rw [pow_mul']
  exact cost_bits hB h1 h2 (by positivity) hx (pow_le_pow_left₀ (by positivity) hd _) hr

lemma lip_le (d : ℕ) :
    Real.sqrt 2 * (18 * ((2+(d:ℝ))^72)^8) ≤ lip d := by
  let B := 2 * (1+(d:ℝ))
  have hB : 2 ≤ B := by unfold B; linarith
  have hB' : 1 ≤ B := by linarith
  have h : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hr : 2+(d:ℝ) ≤ B := by unfold B; linarith
  have h36 : 2*18 ≤ B^6 := by
    exact (show (2:ℝ)*18 ≤ 2^6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hB _)
  calc
    _ ≤ 2 * (18 * (B^72)^8) := by gcongr
    _ = (2*18) * (B^72)^8 := (mul_assoc _ _ _).symm
    _ ≤ B^6 * (B^72)^8 := mul_le_mul_of_nonneg_right h36 (by positivity)
    _ = B^582 := by rw [← pow_mul,← pow_add]
    _ ≤ B^800 := pow_le_pow_right₀ hB' (by decide)

lemma sep_le (d : ℕ) : 9 * ((2+(d:ℝ))^72)^8 ≤ lip d := by
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact (show 9 * ((2+(d:ℝ))^72)^8 ≤ Real.sqrt 2 * (18 * ((2+(d:ℝ))^72)^8) by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
    (lip_le d)

theorem geometric (G : Model d) (M L : ℕ) (hM : 1 ≤ M)
    (hG : G.PresentationHeight M) (hbits : (M:ℝ) ≤ 2^L) :
    ∃ e ≤ copies d L * (1+d)^3, ∃ H : Model e, H.Rationality 2 ∧ H.PresentationHeight 2 ∧
      ∃ φ : Model.Hom G H,
        (∀ x y, H.EquivMod (φ.toFun x) (φ.toFun y) ↔ G.EquivMod x y) ∧
        ∀ x y, 1 ≤ lip d * H.dist (φ.toFun x) (φ.toFun y) ∨
          (2:ℝ)^L * max (G.dist x y) (G.wordDist x y) ≤ H.dist (φ.toFun x) (φ.toFun y) := by
  let k := 2000 * bits d L
  refine ⟨_,dim_bound d (k+1),_,(heights d (k+1)).1,(heights d (k+1)).2,theta G (k+1),
    fun _ _ => theta_injective G,fun x y => ?_⟩
  have hr : 1 ≤ (1+(d:ℝ))*2^L :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  rcases separate (Control.control_explicit d G M hM hG) (vcontrol d) hr
      (sufficient _ _ _ hbits) x y with hs|hs
  · exact Or.inl (hs.trans (mul_le_mul_of_nonneg_right (sep_le d) (sep_nonneg _ _ _ _)))
  right
  have hc := G.compare_word x y
  have h := G.dist_nonneg x y
  have hm : max (G.dist x y) (G.wordDist x y) ≤ (1+(d:ℝ)) * G.dist x y := by
    rw [max_eq_right hc.1,add_mul,one_mul]
    exact hc.2.trans (le_add_of_nonneg_left h)
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^L)).trans
  rw [← mul_assoc,mul_comm ((2:ℝ)^L)]
  exact hs

theorem resolve (G : Model d) (M L : ℕ) (hM : 1 ≤ M)
    (hG : G.PresentationHeight M) (hbits : (M:ℝ) ≤ 2^L)
    (F : Vec d → ℂ) (hF : G.Decoder 1 ((2:ℝ)^L) F) :
    ∃ e ≤ (2000*(L+Nat.log 2 (2+d)+1)+1)*(1+d)^3,
      ∃ H : Model e, H.Rationality 2 ∧ H.PresentationHeight 2 ∧
      ∃ φ : Model.Hom G H, ∃ F', H.Decoder 1 ((2*(1+(d:ℝ)))^800) F' ∧
        ∀ x, F' (φ.toFun x) = F x := by
  let k := 2000 * bits d L
  have hr : 1 ≤ (1+(d:ℝ))*2^L :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have hl : (2:ℝ)^L ≤ (1+(d:ℝ))*2^L := le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨F',hF',he⟩ := transfer (Control.control_explicit _ G M hM hG) (vcontrol d) hr
    (sufficient d M L hbits) (hF.mono le_rfl hl)
  exact ⟨_,dim_bound d (k+1),_,(heights d (k+1)).1,(heights d (k+1)).2,
    theta G (k+1),F',hF'.mono le_rfl (lip_le d),he⟩

#print axioms geometric
#print axioms resolve
end Resolution
end Cyclic.Coord
