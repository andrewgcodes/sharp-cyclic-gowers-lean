import OrdersLowerExactFourAlgebra
import OrdersDenomGrid
import OrdersReturnProb

/-! Uniform denominators for each of the two edge labels and for
the variable small third argument. The only subsequent selection is
over the product of those three denominators. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r n Q q u : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {T : Tri m} {R S δ : ℝ} {z : Vec m}

omit [NeZero p] in
lemma multiple (h : SkewAt γ χ T q R S (q*δ) z) (hu : q ∣ u) :
    SkewAt γ χ T u R S (u*δ) z := by
  obtain ⟨b,rfl⟩ := hu
  intro l x hl hx
  obtain ⟨i,hi⟩ := h l x hl hx
  refine ⟨b*i,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [mul_comm (q:ℝ) (b:ℝ),mul_assoc,mul_assoc,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)

omit [NeZero p] in
lemma weaken {R' S' δ' : ℝ} (h : SkewAt γ χ T q R S δ z)
    (hr : R' ≤ R) (hs : S' ≤ S) (ht : δ ≤ δ') : SkewAt γ χ T q R' S' δ' z := by
  intro l x hl hx
  obtain ⟨i,hi⟩ := h l x (small_mono hl hr) (small_mono hx hs)
  exact ⟨i,hi.trans ht⟩

theorem fixed_q (hQ : 0 < Q) (hd : 3 * δ * (Q:ℝ)^3 < 1)
    (hr : 0 ≤ R) (hr' : R < 1/2) (hs : 0 ≤ S) (hs' : S < 1/2)
    {z₁ z₂ : Vec m} (h₁ : Trial γ χ T Q R S δ z₁) (h₂ : Trial γ χ T Q R S δ z₂)
    (h₃ : ∀ z, smallActive γ χ S z → Trial γ χ T Q R S δ z) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q^16 ∧
      ∀ z, z = z₁ ∨ z = z₂ ∨ smallActive γ χ (S/Q) z →
        SkewAt γ χ T q (R/Q) (S/Q) (q*δ) z := by
  obtain ⟨a,ha,ha',hu⟩ := DenomGrid.bilinear (γ := γ) (χ := χ)
    (slice (omega T) z₁) hQ hd hr hr' hs hs' h₁
  obtain ⟨b,hb,hb',hv⟩ := DenomGrid.bilinear (γ := γ) (χ := χ)
    (slice (omega T) z₂) hQ hd hr hr' hs hs' h₂
  obtain ⟨c,hc,hc',hw⟩ := DenomGrid.trilinear (γ := γ) (χ := χ)
    (omega T) hQ hd hr hr' hs hs' hs hs' (fun l x z hl hx hz => h₃ z hz l x hl hx)
  refine ⟨a*b*c,Nat.mul_pos (Nat.mul_pos ha hb) hc,?_,?_⟩
  · refine (Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc').trans_eq ?_
    rw [← pow_add,← pow_add]
  intro z hz
  rcases hz with rfl|rfl|hz
  · exact multiple (q := a) hu (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact multiple (q := b) hv (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  exact multiple (q := c) (fun l x hl hx => hw l x z hl hx hz) (dvd_mul_left _ _)

omit [NeZero p] in
theorem freeze_nat {X : Type} [Nonempty X] [Fintype X] {E : X → Prop} {l : ℕ}
    (hE : eps n ≤ Cube.pr E) (P : X → ℕ → Prop) (h : ∀ x, E x →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^l ∧ P x q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^l ∧ ∃ E' : X → Prop, (∀ x, E' x → E x) ∧
      eps (n+l) ≤ Cube.pr E' ∧ ∀ x, E' x → P x q := by
  have hp : 0 < 2^l := by positivity
  have he (x : X) : ∃ a : Fin (2^l), E x → P x (a.val+1) := by
    by_cases hx : E x
    · obtain ⟨q,hq,hb,hp⟩ := h x hx
      exact ⟨⟨q-1,by omega⟩,fun _ => by simpa [Nat.sub_add_cancel hq] using hp⟩
    exact ⟨⟨0,hp⟩,fun hh => (hx hh).elim⟩
  choose a ha using he
  obtain ⟨v,hv⟩ := Return.pigeon E a hE
  refine ⟨v.val+1,by omega,v.isLt,_,fun x hx => hx.1,hv,?_⟩
  rintro x ⟨hx,rfl⟩
  exact ha x hx

#print axioms fixed_q
#print axioms freeze_nat
end Cyclic.Orders.NearFour.Exact.HallProof
end
