import OrdersCoefficientsRows

/-! One common integral box after a rational capture. Metric errors can
have an arbitrary alphabet. Only the rational coordinates are projected. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {k d r b n t s : ℕ}

def Thick (B : Balls V) (t : ℕ) (P : V → Prop) (x : V) := ∃ y, P y ∧ B.near t (x-y)

def event (A : H → Prop) (q : H → V) (P : V → Prop) (x : Params k H) :=
  inside A x ∧ P (alt (fun w => q (slot w x)))

lemma Thick.mono {B : Balls V} {P Q : V → Prop} {x : V} (h : Thick B t P x) (ht : t ≤ s)
    (hp : ∀ y, P y → Q y) : Thick B s Q x := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hp _ hy,B.mono ht he⟩

omit [Fintype H] in
lemma event_mono {A R : H → Prop} {q : H → V} {P Q : V → Prop}
    (ha : ∀ x, A x → R x) (hp : ∀ y, P y → Q y) (x : Params k H) (h : event A q P x) :
    event R q Q x := ⟨fun w => ha _ (h.1 w),hp _ h.2⟩

lemma near_alt (B : Balls V) (v w : Word k → V) (h : ∀ i, B.near t (v i - w i)) :
    B.near (2^k*t) (alt v - alt w) := by
  rw [alt,alt,← sum_sub_distrib]
  have hc : (univ : Finset (Word k)).card = 2^k := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
  rw [← hc]
  apply Short.Lift.sum_near
  intro i
  rw [← smul_sub]
  rcases neg_one_pow_eq_or ℤ i.card with he|he
  · rw [he,one_smul]; exact h i
  · rw [he,neg_one_smul]; exact B.inv (h i)

variable [Module ℚ V]

omit [AddCommGroup H] [Fintype H] in
lemma choose_model (B : Balls V) (A : H → Prop) (q : H → V) (U : Fin d → V)
    (h : ∀ x, A x → Thick B s (RBox b U) (q x)) :
    ∃ v : H → Fin d → ℚ, (∀ x, Coords b b (v x)) ∧
      ∀ x, A x → B.near s (q x - Fintype.linearCombination ℚ U (v x)) := by
  have hx (x : H) : ∃ w, Coords b b w ∧
      (A x → B.near s (q x - Fintype.linearCombination ℚ U w)) := by
    by_cases ha : A x
    · obtain ⟨y,hy,he⟩ := h x ha
      obtain ⟨w,hw,rfl⟩ := (rBox_as_map hy).coords
      exact ⟨w,hw,fun _ => he⟩
    · exact ⟨0,Coords.zero _ _,fun a => (ha a).elim⟩
  choose v hv he using hx
  exact ⟨v,hv,he⟩

lemma discrepancy (B : Balls V) (U : Fin d → V) (v : Word k → Fin d → ℚ) (q : Word k → V)
    (hv : ∀ i, B.near s (q i - Fintype.linearCombination ℚ U (v i)))
    (hq : Thick B t (IBox b U) (alt q)) :
    ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^b) ∧
      B.near (2^k*s+t) (Fintype.linearCombination ℚ U (alt v) -
        Fintype.linearCombination ℚ U (Short.rat z)) := by
  obtain ⟨y,hy,he⟩ := hq
  obtain ⟨z,hz,rfl⟩ := iBox_as_map hy
  refine ⟨z,hz,B.join (y := alt q) ?_ he⟩
  apply B.symm
  have hh := near_alt B q (fun i => Fintype.linearCombination ℚ U (v i)) hv
  simpa only [alt,map_sum,map_zsmul] using hh

def liftBits (k d b : ℕ) := exponentBits k * rowBudget (k+1) d b + projectedBits (rowBudget (k+1) d b)
def liftCost (k d s t : ℕ) := s+d*(2^(k+1)*s+t)

lemma scaled_eval (U : Fin d → V) (v : Fin d → ℚ) (z : Fin d → ℤ)
    {m : ℕ} (hm : 0 < m) (he : (m:ℚ) • v = Short.rat z) (D : ℕ) :
    (D:ℚ)⁻¹ • Fintype.linearCombination ℚ U v =
      ev (fun i => ((m*D:ℕ):ℚ)⁻¹ • U i) z := by
  have h : Fintype.linearCombination ℚ U (Short.rat z) = ev U z :=
    Short.Individual.evaluate_int U z
  have h' : ev (fun i => ((m*D:ℕ):ℚ)⁻¹ • U i) z =
      ((m*D:ℕ):ℚ)⁻¹ • ev U z := by
    rw [ev,ev,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [h',← h,← he,map_smul,Nat.cast_mul,mul_inv_rev,mul_smul,
    inv_smul_smul₀ (by positivity : (m:ℚ) ≠ 0)]

theorem metric_lift (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d b s t : ℕ} {H V : Type}
      [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (A : H → Prop) (q : H → V) (U : Fin d → V),
      (∀ x, A x → Thick B s (RBox b U) (q x)) →
      eps n ≤ Cube.pr (event (k := k+1) A q (Thick B t (IBox b U))) →
      ∃ (S : H → Prop) (N : ℕ), (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
        0 < N ∧ N ≤ 2^(liftBits k d b) ∧
        ∀ x, S x → Thick B (liftCost k d s t)
          (IBox (liftBits k d b) (fun i => (N:ℚ)⁻¹ • U i)) (q x) := by
  obtain ⟨C,hC,h⟩ := common_denominator k
  refine ⟨C,hC,?_⟩
  intro n d b s t H V _ _ _ _ B hB A q U hq hE
  let E := event (k := k+1) A q (Thick B t (IBox b U))
  let L := Fintype.linearCombination ℚ U
  obtain ⟨v,hv,he⟩ := choose_model B A q U hq
  let f := fun (u : {u // E u}) i => v (slot i u.val)
  have hf (u : {u // E u}) : ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^b) ∧
      B.near (2^(k+1)*s+t) (L (alt (f u)) - L (Short.rat z)) :=
    discrepancy B U (f u) (fun i => q (slot i u.val)) (fun i => he _ (u.property.1 i)) u.property.2
  obtain ⟨π,D,hD,hd,hπ,hr,hint⟩ := metric_project B hB L f (fun _ _ => hv _) hf
  have ha : eps n ≤ Cube.pr (fun x : Params (k+1) H => inside A x ∧
      ∀ i, ∃ z : ℤ, alt (fun w => π (v (slot w x))) i = z) := by
    apply hE.trans
    exact Cube.pr_mono fun x hx => ⟨hx.1,hint ⟨x,hx⟩⟩
  obtain ⟨S,m,hs,hpr,hm,hb,hdiv⟩ := h A (fun x => π (v x)) (fun x _ => (hπ _ (hv x)).1) ha
  refine ⟨S,m*D,hs,hpr,Nat.mul_pos hm hD,?_,?_⟩
  · unfold liftBits
    rw [pow_add]
    exact Nat.mul_le_mul hb (hd.trans (Nat.pow_le_pow_right (by decide)
      (by unfold projectedBits; omega)))
  intro x hx
  obtain ⟨z,hz,hz'⟩ := clear_vector hb (hπ _ (hv x)).2 (hdiv x hx)
  refine ⟨_,⟨z,hz,scaled_eval U _ z hm hz' D⟩,?_⟩
  exact B.join (he x (hs x hx)) (hr (v x))

#print axioms near_alt
#print axioms metric_lift
end Cyclic.Orders.Coefficients
end
