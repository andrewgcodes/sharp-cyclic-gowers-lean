import PartnersRankMatrices

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false
open Network.Compare Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n L a b c d e k r j m : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z : Forms (X d)} {A F : Finset V}
  {E : Triple H → Prop} {p q u : H → H → Map d V} {π : Map d (X d)}

omit [AddCommGroup H] in
theorem sharp_restore (g : Given n K B S T P W) (hn : n ≤ m)
    (hπ : ∀ z ∈ Z.dualCoannihilator, π z = z) (hz : Inexpensive (2^m) R (cloud T) Z)
    {Q : Fin j → V} (hW : ∀ v, RBox m W v → RBox m Q v) {x : H} (hx : S x)
    (hc : Inexpensive (2^m) R (cloud T) (A₁ x))
    {J : Map d V} (hj : Factors J (A₁ x)) (hq : ∀ i, RBox b Q (columns π (P x - J) i)) :
    ∃ C : Finset V, len C ≤ K * (R*R) ∧
      ∀ y, ∃ v ∈ C, RBox (rowBits m b) Q (B x y - v) := by
  let D := P x - (P x - J).comp π
  let f := fun y => D (Short.rat (T y))
  obtain ⟨t,ht,he⟩ := g.obs x hx
  have hf : len (values f) ≤ R*R :=
    (observed_range T (M := D) (omitted hπ hj)).trans (hc.sup hz).2
  refine ⟨values t + values f,H6.sum_bound ht hf,?_⟩
  intro y
  refine ⟨t y + f y,add_mem_add (value_mem t y) (value_mem f y),?_⟩
  have hm := hn.trans (Nat.le_add_right m b)
  have hvec := (smallVec_rat (by positivity) (g.hT y)).bits_mono hm
  have h₁ : RBox ((m+b)^5) Q (((P x-J).comp π) (Short.rat (T y))) := by
    rw [expand]
    exact box_combo_bits (g.hn.trans hm) (g.hd.trans hm) hvec (f := columns π (P x-J))
      (fun i => box_bits_mono (hq i) (Nat.le_add_left _ _))
  have h₂ : RBox m W (B x y - P x (Short.rat (T y)) - t y) := box_bits_mono (he y) hn
  unfold rowBits
  convert h₁.add (hW _ h₂) using 1
  simp only [f,D,LinearMap.sub_apply]
  abel

set_option exponentiation.threshold 1024 in
theorem sharp_finish (hMix : MixedAt a c) (g : Given n K B S T P W)
    (hkl : K ≤ 2^L) (hl : 1 ≤ L) (hln : L ≤ n)
    (h : State n K m b (K^a) F T U P A₁ A₂ A₃ Z (unary₁ p) (unary₂ q) (unary₃ u) E)
    (hW : ∀ s v M, Network.Box M W v → Network.Box M (U s) v)
    (hr : r ≤ m) (hA : A.card ≤ 2^m) (hf : F.card ≤ 2^m)
    (hp : ∀ i, S i → BoundedColumns A (P i)) (hes : ∀ t, E t → S t.1) :
    Cover B K c (1+(a+a)) (r+d*(c*L)) (rowBits m (columnBits c b m)) := by
  have hnm := (Nat.le_self_pow (by decide : 270 ≠ 0) n).trans h.height
  obtain ⟨s,π,Y,j,Q,hπ,hY,hj,hW',hq⟩ := sharp_slice hMix (g.hn.trans hnm) (g.hd.trans hnm)
    hr g.hk hkl hl (hln.trans hnm) hA hf hp h.mass hes h.common.1 h.good
  have hC (x : H) (hx : Y x) := sharp_restore g hnm hπ h.common
    (fun v h => hW' v (hW s v _ h)) (hq x hx).1 (h.c₁ x)
    (hq x hx).2.1 (hq x hx).2.2
  choose! C hC' hc using hC
  refine ⟨j,hj,Q,Y,
    fun x => if Y x then C x else ∅,hY,?_,?_⟩
  · intro x
    by_cases hx : Y x
    · simp only [if_pos hx,pow_add,pow_one]
      exact hC' x hx
    · simp only [if_neg hx,len,card_empty,Nat.cast_zero]
      exact pow_nonneg (zero_le_two.trans g.hk) _
  · intro x hx
    simp only [if_pos hx]
    exact hc x hx

def outputBits (c n : ℕ) := rowBits (stageHeight n) (columnBits c fullBits (stageHeight n))

def rankCount (d k c L : ℕ) := k + 20*(d+1)*d + d*(c*L)

/-- The existing comparison uses exactly twenty times d+1 anchors.
Neither selection of partners nor projection adds any output columns. -/
theorem sharp_observed {G : Finset (H → V)} (hMix : MixedAt fullLoss c)
    (g : Given n K B S T P W) (hkl : K ≤ 2^L) (hl : 1 ≤ L) (hln : L ≤ n)
    (hk : k ≤ n) (hF : len G ≤ K) (ha : Available K B G) (hS : size H/K ≤ num S)
    (hA : A.card ≤ 2^n) (hP : ∀ x, S x → BoundedColumns A (P x)) :
    Cover B K c stageExpense (rankCount d k c L) (outputBits c n) := by
  obtain ⟨E,p,q,r,s,A₁,A₂,A₃,U,L',he,hframe,h₁,h₂,h₃,hw,hl',hv⟩ :=
    compare_explicit g.hn g.hd g.hk hF ha hS g.hT hA hP g.obs
  have hK := pow_le_pow_right₀ (one_le_two.trans g.hk) (by decide : 16 ≤ 18)
  obtain ⟨J₁,J₂,J₃,h⟩ := start g (observed_height g.hn) he
    (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)
    (fun a => (h₁ a).mono le_rfl hK) (fun a => (h₂ a).mono le_rfl hK)
    (fun a => (h₃ a).mono le_rfl hK) hv
  obtain ⟨i,j,l,Z,Y,hy,h'⟩ := remove_partners g h hw hframe
  have h'₁ := fullHeight_ge (resultBits n)
  have h'₂ := (le_form n).trans ((form_result n).trans h'₁)
  exact sharp_finish hMix g hkl hl hln h' hw ((observed_rank g.hn g.hd hk).trans h'₁)
    (hA.trans (Nat.pow_le_pow_right (by decide) h'₂))
    (hl'.trans (Nat.pow_le_pow_right (by decide) h'₁)) hP (fun t ht => (hframe _ (hy _ ht)).1.1)

#print axioms sharp_finish
#print axioms sharp_observed

end Cyclic.Partners.Rank
end
