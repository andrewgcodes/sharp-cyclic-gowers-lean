import OrdersPromoteExactFourAdvance

/-! The dilation allowance and the two cardinality allowances decrease
at every stage. The state depends only on the support of the current law. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset Balls
open scoped Classical Pointwise
set_option autoImplicit false
variable {G L I : Type} [AddCommGroup G] [AddCommGroup L]
  {R H J N D U : ℕ} {P : Finset I} {V : Set G} {S : Finset L}
  {M : L →+ (I → G)}

structure Schedule (J N H R D : ℕ) where
  scale : ℕ → ℕ
  room : ℕ → ℕ
  money : ℕ → ℕ
  start : scale 0 ≤ 2^H
  finish : 1 ≤ scale N
  stop : J / 2^N = 0
  room_start : room 0 + H + 1 ≤ R
  money_start : money 0 ≤ D
  next : ∀ r < N, ∃ q d e, Step r R (scale r) (scale (r+1)) (J/2^r) q d e ∧
    updates r * e + 1 + room (r+1) ≤ room r ∧
    updates r * fee r d (J/2^r) + money (r+1) ≤ money r ∧
    testBits r (J/2^r) ≤ updates r * fee r d (J/2^r)

def Result (S : Finset L) (P : Finset I) (M : L →+ (I → G)) (V : Set G)
    (H U D R : ℕ) : Prop :=
  ∃ S' ⊆ S, ∃ P' ⊆ P, ∃ Z : Set G, SymmZero Z ∧ S.card ≤ 2^U*S'.card ∧
    P.card ≤ 2^D*P'.card ∧ (∀ i ∈ S', deltas (M i) P' ⊆ Z) ∧
    HalvingCover (sums (2^H) Z) (sums (2^R) V) D

lemma Result.mono {H' U' D' R' : ℕ} (h : Result S P M V H U D R)
    (hv : SymmZero V) (hh : H' ≤ H) (hu : U ≤ U') (hd : D ≤ D') (hr : R ≤ R') :
    Result S P M V H' U' D' R' := by
  obtain ⟨T,hT,Q,hQ,Z,hz,hs,hq,ht,hc⟩ := h
  exact ⟨T,hT,Q,hQ,Z,hz,hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)),
    hq.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)),ht,
    hc.mono (sums_order hz.1 (Nat.pow_le_pow_right (by decide) hh))
      (sums_order hv.1 (Nat.pow_le_pow_right (by decide) hr)) hd⟩

namespace Schedule

variable (p : Schedule J N H R D)

def state (M : L →+ (I → G)) (V : Set G) (P : Finset I) (r : ℕ) (μ : Law ↥S) : Prop :=
  ∃ (e c : ℕ), e + p.room r + H + 1 ≤ R ∧ c + p.money r ≤ D ∧
    ∃ Q ⊆ P, Q.Nonempty ∧ P.card ≤ 2^c * Q.card ∧
      ∃ Z : Set G, SymmZero Z ∧ Trace R e c Z V ∧ Invariant M Q Z μ (p.scale r) (J/2^r)

lemma initial (hp : P.Nonempty) (hv : SymmZero V)
    (h : ∀ i ∈ S, HalvingCover (sums (2^H) (deltas (M i) P)) V J) (μ : Law ↥S) :
    p.state M V P 0 μ := by
  refine ⟨0,0,by simpa using p.room_start,by simpa using p.money_start,P,Subset.rfl,
    hp,by simp,V,hv,Trace.start V R,?_⟩
  intro i _
  rw [pow_zero,Nat.div_one]
  exact cost_of_cover ((h i i.property).mono
    (sums_order (deltas_symm _ hp).1 p.start) Set.Subset.rfl le_rfl)

lemma successor (r : ℕ) (hr : r < N) (μ : Law ↥S) (hm : p.state M V P r μ) :
    ∃ ok : Tree (↥S) (depth r) → Prop,
      (powerLaw μ (depth r)).probability (fun w => ¬ok w) ≤ failure r ∧
        ∀ z ν, VisibleSupport r μ ok z ν → p.state M V P (r+1) ν := by
  obtain ⟨q,d,e,hstep,he,hc,ht⟩ := p.next r hr
  obtain ⟨a,c,ha,hd,Q,hQ,hq,hsize,Z,hz,htr,hi⟩ := hm
  obtain ⟨ok,hok,h⟩ := hstep.advance hz hq hi
  refine ⟨ok,hok,?_⟩
  intro z ν hs
  obtain ⟨Q',hQ',hq',hsize',W,hw,htr',hi'⟩ := h z ν hs
  refine ⟨a+(updates r*e+1), c+updates r*fee r d (J/2^r),by omega,by omega,
    Q',hQ'.trans hQ,hq',?_,W,hw,htr.compose htr',?_⟩
  · rw [pow_add,Nat.mul_assoc]
    exact hsize.trans (Nat.mul_le_mul_left _ (hsize'.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))))
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  exact hi'

lemma finish_state (hv : SymmZero V) {μ : Law ↥S}
    (hm : p.state M V P N μ) (hsize : S.card ≤ 2^U*(univ.filter (fun i => 0 < μ.mass i)).card) :
    Result S P M V H U D R := by
  obtain ⟨e,c,he,hc,Q,hQ,hq,hsize',Z,hz,htr,hi⟩ := hm
  let T := univ.filter (fun i => 0 < μ.mass i)
  refine ⟨T.image Subtype.val,?_,Q,hQ,sums 2 Z,hz.iter _,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  · rw [card_image_of_injective _ Subtype.val_injective];exact hsize
  · exact hsize'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro i hi'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    have h₀ := hi x (mem_filter.mp hx).2
    rw [p.stop] at h₀
    have hu := deltas_symm (M x) hq
    exact (sums_single hu.1 p.finish).trans (cost_zero
      (sums_finite (deltas_finite _ _) _) (sums_null hu.1 _) hz h₀)
  have hle : 2^H * 2^(e+1) ≤ 2^R := by
    rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ((htr.dilate 1) _ hle).mono Set.Subset.rfl (sums_order hv.1 hle) (by omega)

end Schedule
#print axioms Schedule.successor
#print axioms Schedule.finish_state
end Cyclic.Orders.NearFour.Exact.Halve
end
