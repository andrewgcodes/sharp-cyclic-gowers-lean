import OrdersPartnersBalanceChart
import OrdersPartnersBalanceForm
import OrdersCoordPair

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

namespace Rarity.Horizontal

variable (g : Cycle G p) {l : Z d}

def speed := hor G (g.path 1)

lemma speed_integral : integral ((p:ℝ) • speed g) := by
  have he : G.EquivMod 0 (g.path p) := by
    simpa only [g.zero] using g.periodic 0 p (by simp)
  obtain ⟨y,hy,hy'⟩ := Model.equiv_iff.mp he
  rw [G.zero_mul] at hy'
  subst y
  intro j
  have hv := hy (Trunc.key G 2 j)
  rw [g.first _ _ (key_one G j),Int.cast_natCast] at hv
  exact hv

lemma speed_shift (h : ℤ) :
    hor G ((g.shift h).path 1) = speed g := by
  funext i
  exact (g.shift_agree h 1 _ (Trunc.key_low G 2 i)).symm

lemma speed_x (h : ℤ) :
    hor G (g.x h) = fun i => Int.fract ((h:ℝ)*speed g i) :=
  funext fun i => g.x_first h _ (key_one G i)

lemma speed_gamma (h : ℤ) :
    hor G (g.gamma h) = fun i => (⌊(h:ℝ)*speed g i⌋:ℝ) :=
  funext fun i => g.gamma_first h _ (key_one G i)

lemma second (hl : ∀ i, G.w i ≠ 2 → l i = 0) (h : ℤ) :
    pairing l (g.path (1+h)) - pairing l (g.path 1) - pairing l (g.path h) =
      (h:ℝ) * pairing l (lead 2 g.path) := by
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : G.w i = 2
  · have he := g.second 1 h i hi
    rw [Int.cast_one,one_mul] at he
    rw [← mul_sub,← mul_sub,he]
    ring
  simp [hl i hi]

lemma shift_formula (hl : ∀ i, G.w i ≠ 2 → l i = 0)
    {A : LinearMap.BilinForm ℝ (Vec (Size G))} (ha : Correct G l A) (h : ℤ) :
    pairing l ((g.shift h).path 1 - g.path 1) =
      (h:ℝ)*pairing l (lead 2 g.path) - A (hor G (g.x h)) (speed g) -
        A (speed g) (hor G (g.gamma h)) := by
  have h₁ := ha (g.x h) ((g.shift h).path 1)
  have h₂ := ha (G.mul (g.x h) ((g.shift h).path 1)) (g.gamma h)
  have h₃ := ha (g.x h) (g.gamma h)
  rw [speed_shift] at h₁
  rw [g.shift_recover,hor_mul,speed_shift,map_add,LinearMap.add_apply] at h₂
  rw [g.x_mul_gamma] at h₃
  rw [map_sub]
  linarith only [h₁,h₂,h₃,second g hl h]

variable (L : Test (Pair.H G))

def Strong := ∀ i j, G.w i + G.w j = L.k+1 →
  pairing (side L) (G.comm (axis i 1) (axis j 1)) = 0

lemma weak_one (hs : ¬Strong L) : L.k = 1 := by
  have h : ¬2 ≤ L.k := fun h => hs (side_kills L h)
  have := L.pos
  omega

lemma weak_support (hs : ¬Strong L) : ∀ i, G.w i ≠ 2 → side L i = 0 :=
  fun i hi => side_support L i (by rw [weak_one L hs]; exact hi)

lemma weak_skew (hs : ¬Strong L) {A : LinearMap.BilinForm ℝ (Vec (Size G))}
    (ha : Correct G (side L) A) : ∃ x y, A x y ≠ A y x := by
  by_contra! he
  exact hs fun _ _ _ => by rw [ha.bracket,he,sub_self]

lemma weak_value (hs : ¬Strong L) {A : LinearMap.BilinForm ℝ (Vec (Size G))}
    (ha : Correct G (side L) A) (h : ℤ) :
    L.value (g.pair h).path = pairing (base L) (g.path 1) + (h:ℝ) * pairing (side L) (lead 2 g.path)
      - A (fun i => Int.fract ((h:ℝ)*speed g i)) (speed g)
      - A (speed g) (fun i => (⌊(h:ℝ)*speed g i⌋:ℝ)) := by
  have hk := weak_one L hs
  rw [label_lead_one L _ hk]
  conv_lhs => simp only [g.pair_left,g.pair_right,hk,lead,zero_add,g.zero,(g.shift h).zero,sub_zero,sub_self]
  have ht := shift_formula g (weak_support L hs) ha h
  rw [speed_x,speed_gamma] at ht
  rw [ht]
  ring

#print axioms speed_integral
#print axioms shift_formula
#print axioms weak_value
end Rarity.Horizontal

end Cyclic.Orders.Nil.Balance
end
