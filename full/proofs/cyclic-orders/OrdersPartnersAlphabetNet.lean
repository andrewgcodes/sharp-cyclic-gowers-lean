import OrdersPartnersAlphabetBasic

noncomputable section
namespace Cyclic.Orders.Agreement.Alphabet
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise
open Coefficients Denom.Exact Counting
open Cube (defect values pr)
variable {X H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {t n m a b d r j k c : ℕ} {B : Balls V} {A D : Finset V} {P : Fin d → V}

variable [Module ℚ V]
lemma scale_near (hB : Short.Lift.Stable B) {x : V} (h : B.near t x) (l : ℕ) :
    B.near t (l • x) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact hB _ h

lemma descale (hB : Short.Lift.Stable B) {x : V} {l : ℕ} (hl : 0 < l)
    (hl' : l ≤ 2^b) (h : Thick B t (RBox a P) (l • x)) :
    Thick B t (RBox (a+b) P) x := by
  obtain ⟨y,⟨D,z,hD,hD',hz,he⟩,hy⟩ := h
  have hp : (l:ℚ) ≠ 0 := by positivity
  refine ⟨(l:ℚ)⁻¹ • y,⟨D*l,z,Nat.mul_pos hD hl,?_,?_,?_⟩,?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul hD' hl'
  · exact fun i => (hz i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · rw [mul_smul,← Nat.cast_smul_eq_nsmul ℚ l,smul_inv_smul₀ hp,he]
  · have hh := hB (l:ℚ)⁻¹ hy
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hp] at hh
    exact hh

omit [Module ℚ V] in
lemma clear_three {Q R : Fin d → V} {x y z : V}
    (hx : RBox b P x) (hy : RBox b Q y) (hz : RBox b R z) :
    ∃ l : ℕ, 0 < l ∧ l ≤ 2^(b+b+b) ∧
      Network.Word (2^(b+b+b)) P (l • x) ∧
      Network.Word (2^(b+b+b)) Q (l • y) ∧
      Network.Word (2^(b+b+b)) R (l • z) := by
  obtain ⟨D,u,hD,hd,hu,hx⟩ := hx
  obtain ⟨E,v,hE,he,hv,hy⟩ := hy
  obtain ⟨F,w,hF,hf,hw,hz⟩ := hz
  have hx' : Network.Word (2^b) P (D • x) := ⟨_,hu,hx⟩
  have hy' : Network.Word (2^b) Q (E • y) := ⟨_,hv,hy⟩
  have hz' : Network.Word (2^b) R (F • z) := ⟨_,hw,hz⟩
  simp only [pow_add]
  refine ⟨D*E*F,by positivity,Nat.mul_le_mul (Nat.mul_le_mul hd he) hf,?_,?_,?_⟩
  · rw [show D*E*F = E*F*D by ring,mul_smul]
    exact hx'.scale (Nat.mul_le_mul he hf)
  · rw [show D*E*F = D*F*E by ring,mul_smul]
    exact hy'.scale (Nat.mul_le_mul hd hf)
  rw [mul_smul]
  exact hz'.scale (Nat.mul_le_mul hd he)

def budget (b : ℕ) := ((b+b+b+1)^17)^42
def total (b : ℕ) := budget b * (b+b+b+b) + (budget b + (b+b+b)) + b + 1

lemma growth_total {l : ℕ → ℕ} (h : Growth l) : Growth (fun m => total (l m)) :=
  let j := (h.add h).add h
  let y := ((j.add (Growth.const 1)).pow 17).pow 42
  (((y.mul (j.add h)).add (y.add j)).add h).add (Growth.const 1)

/-- Clear the three denominators separately for each assertion and undo
the common multiple on the captured first term. -/
theorem triads (B : Balls V) (hB : Short.Lift.Stable B) (hb : 2 ≤ b)
    (hd : d ≤ b) (ha : A.card ≤ 2^b) (U : H → Fin d → V) (hu : ∀ x i, U x i ∈ A) :
    ∃ (k : ℕ) (P : Fin k → V) (E : H × H → Prop),
      k ≤ total b ∧ (∀ i, P i ∈ A) ∧ num E ≤ size H ^ 2 / 20 ∧
      ∀ x y, ¬ E (x,y) → ∀ X Y Z : V,
        Fits B t b (U x) X → Fits B t b (U y) Y → Fits B t b (U (x+y)) Z →
        B.near (b*t) (X+Y+Z) → Fits B t (total b) P X := by
  let a := b+b+b
  let n := (a+1)^17
  let l := (b+b+b+b)*t
  have hba : b ≤ a := by unfold a; omega
  have han : a ≤ n := (Nat.le_succ a).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨S,hS,hs⟩ := Uses.alphabet (hb.trans hba)
    (ha.trans (Nat.pow_le_pow_right (by decide) hba))
  have hmem (x : H) (v : Network.Vec d) (hv : Network.Small (2^a) v) :
      Network.ev (U x) v ∈ S :=
    hs _ ⟨d,hd.trans hba,U x,hu x,(show IBox a (U x) _ from ⟨v,hv,rfl⟩).rational⟩
  let R : Network.Rel H d := fun x y u v w =>
    Network.Small (2^a) u ∧ Network.Small (2^a) v ∧ Network.Small (2^a) w ∧
    B.near l (Network.ev (U x) u + Network.ev (U y) v + Network.ev (U (x+y)) w)
  have hvalid : Net.Valid B l (2^n) U S R := by
    rintro x y u v w ⟨hx,hy,hz,hh⟩
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) han
    exact ⟨fun i => (hx i).trans hm,fun i => (hy i).trans hm,fun i => (hz i).trans hm,
      hmem x _ hx,hmem y _ hy,hmem (x+y) _ hz,hh⟩
  obtain ⟨k,P,E,hk,hp,hE,he⟩ := Net.network ((hb.trans hba).trans han)
    ((hd.trans hba).trans han) hS hvalid hB
  refine ⟨k,P,E,hk.trans (show budget b ≤ total b by unfold total; omega),?_,hE,?_⟩
  · intro i
    obtain ⟨x,j,e⟩ := hp i
    rw [e]; exact hu _ _
  rintro x y hxy X Y Z ⟨u,hu',hX⟩ ⟨v,hv',hY⟩ ⟨w,hw',hZ⟩ hw
  have ht : B.near l (u+v+w) := by
    unfold l
    rw [add_mul,add_mul,add_mul]
    convert B.minus hw (B.triangle (B.triangle hX hY) hZ) using 1 <;> abel
  obtain ⟨l',hl,hl',⟨u',hu',eu⟩,⟨v',hv',ev⟩,⟨w',hw',ew⟩⟩ := clear_three hu' hv' hw'
  have hr : R x y u' v' w' := by
    refine ⟨hu',hv',hw',?_⟩
    rw [← eu,← ev,← ew,← smul_add,← smul_add]
    exact scale_near hB ht _
  have hs' := (he x y hxy _ _ _ hr).1
  rw [← eu] at hs'
  obtain ⟨z,hz,hz'⟩ := descale hB hl hl' hs'
  refine ⟨z,hz.mono (show budget b + (b+b+b) ≤ total b by unfold total; omega),?_⟩
  have hz'' : B.near (b*t + budget b*((b+b+b+b)*t)) (X-z) := B.join hX hz'
  exact B.mono (by rw [← mul_assoc, ← add_mul]; apply Nat.mul_le_mul_right; unfold total; omega) hz''

#print axioms triads

end Cyclic.Orders.Agreement.Alphabet
end
