import OrdersGowersNearFourCanonical
import U3Partners
import U3LinkCoordinates

/-! Apply the digit predictor to the integer-valued vector given by
the difference between a lift and its canonical representatives. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Priority
open Finset Sharp U3.Predict
open Cube (len)
open scoped Classical Pointwise
set_option autoImplicit false
variable {A n p r : ℕ} [NeZero p] {Y : ZMod p → Vec r} {β : Fin r → ZMod p}

theorem digit_bound (hy : Lifts n Y)
    (hβ : ∀ i x, ∃ u : ℤ, Y x i = canonical β x i + u) :
    (univ.image (fun x => Y x - canonical β x)).card ≤ 2^((n+3)*r) := by
  let I := Icc (-((2:ℤ)^n+1)) ((2:ℤ)^n+1)
  let dec (v : Fin r → I) : Vec r := fun i => ((v i).val:ℝ)
  have hx (x) (i) : ∃ z : I, (z.val:ℝ) = (Y x - canonical β x) i := by
    obtain ⟨z,hz⟩ := hβ i x
    have he : |(z:ℝ)| ≤ 2^n+1 := by
      rw [abs_le]
      have h := abs_le.mp (hy.bound x i)
      have hc := canonical_range β x i
      constructor <;> linarith
    have hi : |z| ≤ (2:ℤ)^n+1 := by exact_mod_cast he
    exact ⟨⟨z,mem_Icc.mpr (abs_le.mp hi)⟩,by simp only [Pi.sub_apply,hz,add_sub_cancel_left]⟩
  have hs : univ.image (fun x => Y x - canonical β x) ⊆ univ.image dec := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    choose z hz using hx x
    exact mem_image.mpr ⟨z,mem_univ _,funext hz⟩
  apply ((card_le_card hs).trans card_image_le).trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
  apply Nat.pow_le_pow_left
  unfold I
  rw [Int.card_Icc,pow_add]
  have h : (0:ℤ) < 2^n := by positivity
  have e : ((2:ℕ)^n:ℤ) = 2^n := by simp
  omega

theorem graph_bound {f : ZMod p → Vec r} (hf : Regular n f) :
    len (graph univ f + graph univ f) ≤ (2:ℝ)^n * len (univ : Finset (ZMod p)) := by
  let T := Cube.values (defect f)
  let φ := fun z : Vec r × ZMod p => (z.2, z.1 + f z.2)
  have h : graph univ f + graph univ f ⊆ (T ×ˢ univ).image φ := by
    intro z hz
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨(defect f (x,y),x+y),
      mem_product.mpr ⟨Cube.value_mem _ _,mem_univ _⟩,?_⟩
    simp [φ,defect]
  refine ((Cube.len_mono h).trans (Cube.len_image _ _)).trans ?_
  rw [Cube.len_prod]
  exact mul_le_mul_of_nonneg_right (show len T ≤ 2^n by
    unfold len; exact_mod_cast (show T.card ≤ 2^n from hf)) (Cube.len_nonneg _)

theorem predict (A : ℕ) (_hA : 1 ≤ A) :
    ∃ (b : ℕ) (θ : ℕ → ℕ), ∀ {n p r : ℕ} [Fact (Nat.Prime p)], 2 ≤ n → θ n < p →
      ∀ {Y : ZMod p → Vec r}, Lifts (A*n) Y → ∀ β : Fin r → ZMod p,
      (∀ i x, ∃ u : ℤ, Y x i = canonical β x i + u) →
      ∃ d ≤ b*n, ∃ (γ : Fin d → ZMod p) (ν : ZMod p → Vec r → ℝ),
        Good (b*n) univ (fun x => Y x - canonical β x) γ ν := by
  let a := (A+3)*A+2*A
  obtain ⟨b,θ,h⟩ := U3.Predict.of_stage U3.Lifts.frequency_stage a
  refine ⟨b,θ,?_⟩
  intro n p r hp hn ht Y hy β hβ
  apply h hn (Fact.out : Nat.Prime p) ht univ
  · simp only [len,card_univ,ZMod.card]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  · have he : (A*n+3)*r ≤ a*n^2 := by
      calc
        _ ≤ ((A+3)*n)*(A*n) := Nat.mul_le_mul (by nlinarith) hy.size
        _ = ((A+3)*A)*n^2 := by ring
        _ ≤ a*n^2 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    unfold len
    exact_mod_cast (digit_bound hy hβ).trans (Nat.pow_le_pow_right (by decide) he)
  · have he : A*n + r ≤ a*n := by
      refine (Nat.add_le_add_left hy.size _).trans ?_
      rw [← two_mul,← mul_assoc]
      exact Nat.mul_le_mul_right n (Nat.le_add_left _ _)
    have ht' : Regular (a*n) (fun x => Y x - canonical β x) :=
      Nat.le_trans (regular_digit hy.regular β) (Nat.pow_le_pow_right (by decide) he)
    exact graph_bound ht'

#print axioms predict
end Cyclic.Orders.NearFour.Priority
end
