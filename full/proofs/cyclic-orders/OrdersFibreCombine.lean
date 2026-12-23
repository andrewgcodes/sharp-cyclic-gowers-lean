import OrdersFibreDiagonal

/-! Combine the lower-order approximation and the diagonally evaluated
one. The same rational scalar acts on the correction and every box
generator. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

variable {f : H → V} {r L M a c : ℕ}

section
omit [Module ℚ V]

lemma Close.pair {P : Fin k → V} {Q : Fin d → V} {x y : V}
    (h : Close B P L x) (g : Close B Q M y) :
    Close B (Fin.append P Q) (L+M) (x+y) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨u,hu,hf⟩ := g
  refine ⟨v+u,(hv.mono (Nat.le_add_right L M)).append (hu.mono (Nat.le_add_left M L)),?_⟩
  rw [add_sub_add_comm]
  exact B.triangle he hf

lemma output.mono (h : output B D r L f) (hl : L ≤ M) : output B D r M f := by
  obtain ⟨T,d,P,hd,hP,hT,he⟩ := h
  exact ⟨T,d,P,hd.trans hl,fun i => (hP i).mono hl,fun x => (hT x).mono hl,
    fun c => (he c).mono hl⟩

lemma output.raise (h : output B D r L f) : output B D (r+1) (L+L+1) f := by
  obtain ⟨T,d,P,hd,hP,hT,he⟩ := h
  refine ⟨T,d,P,by omega,fun i => (hP i).mono (by omega),fun x => (hT x).mono (by omega),?_⟩
  intro u
  rw [steps_succ]
  exact (he _).sub (he _)

lemma output.add {g : H → V} (h : output B D r L f) (h' : output B D r M g) :
    output B D r (L+M+1) (f+g) := by
  obtain ⟨T,d,P,hd,hP,hT,he⟩ := h
  obtain ⟨U,k,Q,hk,hQ,hU,hv⟩ := h'
  refine ⟨T+U,d+k,Fin.append P Q,by omega,?_,fun x => (hT x).add (hU x),?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (hP _).mono (by omega)
    | right i => rw [Fin.append_right]; exact (hQ _).mono (by omega)
  · intro u
    rw [add_sub_add_comm,steps_plus]
    exact ((he _).pair (hv _)).mono (Nat.le_succ _)

lemma output.diagonal (m : ℕ) :
    ∃ c : ℕ, ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V] {B : Balls V}
    {D : Finset V} {F : (Fin m → H) → V} {L : ℕ}, All B D F L →
    output B D (m+1) (L+c*(L+1)) (diag F) := by
  obtain ⟨c,hc⟩ := high m
  refine ⟨c,?_⟩
  intro H V _ _ B D F L h
  obtain ⟨k,P,U,hk,hP,hU,he⟩ := h
  refine ⟨diag U,k,P,by omega,fun i => (hP i).mono (by omega),
      fun x => (hU _).mono (by omega),?_⟩
  intro u
  exact (hc (F-U) he u).mono (Nat.le_add_left _ _)

end

lemma steps_rat (f : H → V) (q : ℚ) (u : Params r H) :
    stepsAt (q • f) u = q • stepsAt f u := by
  simp only [stepsAt,alt,Pi.smul_apply,smul_sum,smul_comm q]

lemma output.mul (h : output B D r L f) (hB : Short.Lift.Stable B)
    {q : ℚ} (hq : Short.SmallRat (2^a) q) : output B D r (L+a) (q • f) := by
  obtain ⟨T,d,P,hd,hP,hT,he⟩ := h
  refine ⟨q • T,d,fun i => q • P i,by omega,fun i => (hP i).smul hq,
    fun x => (hT x).smul hq,?_⟩
  intro u
  rw [← smul_sub,steps_rat]
  exact ((he _).scale hB q).mono (Nat.le_add_right _ _)

def signBits (m : ℕ) :=
  let q := (signFact m : ℚ)⁻¹
  q.num.natAbs + q.den

lemma sign_small (m : ℕ) : Short.SmallRat (2^(signBits m)) (signFact m : ℚ)⁻¹ := by
  have h : signBits m ≤ 2^(signBits m) := Nat.lt_two_pow_self.le
  unfold signBits at h
  exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩

lemma output.recover (h : output B D m L (rem m f))
    (h' : output B D (m+1) M (diag (raw (m := m) f))) (hB : Short.Lift.Stable B) :
    output B D (m+1) (L+L+1+M+1+signBits m) f := by
  have hu := (h.raise.add h').mul hB (sign_small m)
  rwa [rem,sub_add_cancel,← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (signFact_ne _)] at hu

def joinBits (a c n : ℕ) :=
  let b := ((n+a+1)^17)^c
  b + b*(n+a+b+1)+b + b*a

lemma join_growth (a c : ℕ) : Growth (joinBits a c) := by
  have h := Growth.base.add (Growth.const a)
  have g := ((h.add (Growth.const 1)).pow 17).pow c
  exact ((g.add (g.mul ((h.add g).add (Growth.const 1)))).add g).add (g.mul (Growth.const a))

/-- Source every new symbol back in the original alphabet before applying
induction. Only a finite moderate set of symbols is required. -/
theorem lower (m : ℕ) (ih : CoarseGlobal m) (a : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ N : ℕ,
      ∀ {p e : ℕ} [Fact (Nat.Prime p)], N ≤ p →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
      (∀ x : H, p^e • x = 0) → ∀ (B : Balls V), Short.Lift.Stable B →
      ∀ (D : Finset V), D.card ≤ 2^n → ∀ f : H → V,
      (∀ u : Params m H, LinearLift.Near B D a (stepsAt f u)) → output B D m (n^R) f := by
  obtain ⟨c,_,hc⟩ := ih
  obtain ⟨R,hR⟩ := join_growth a c
  refine ⟨R,fun n hn => ?_⟩
  have hn' : 2 ≤ (n+a+1)^17 :=
    (by omega : 2 ≤ n+a+1).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨N,hN⟩ := hc _ hn'
  refine ⟨N,?_⟩
  intro p e hp hlarge H V _ _ _ _ hann B hB D hD f h
  obtain ⟨S,hS,hs⟩ := Uses.alphabet (show 2 ≤ n+a by omega)
    (hD.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n a)))
  let E := S.filter (Uses (n+a) D)
  have he (x) (hx : x ∈ E) := (mem_filter.mp hx).2
  have hE : E.card ≤ 2^((n+a+1)^17) := (card_filter_le _ _).trans hS
  have hf (u : Params m H) : ∃ z ∈ E, B.near a (alt (fun w => f (slot w u)) - z) := by
    obtain ⟨z,hz,hh⟩ := h u
    have hz' := hz.mono (Nat.le_add_left a n)
    exact ⟨z,mem_filter.mpr ⟨hs z hz',hz'⟩,hh⟩
  obtain ⟨T,d,P,hd,_,hP,hT,hu⟩ := hN hlarge hann B hB E hE f hf
  apply output.mono _ (hR n hn)
  simp only [joinBits]
  refine ⟨T,d,P,by omega,fun i => ((hP i).bind he).mono (by omega),
    fun x => ((hT x).bind he).mono (by omega),fun u => ?_⟩
  exact (hu u).mono (by omega) (fun _ h' => h'.mono (by omega))

#print axioms lower
#print axioms output.recover
end Coarse
end Cyclic.Orders.Agreement
end
