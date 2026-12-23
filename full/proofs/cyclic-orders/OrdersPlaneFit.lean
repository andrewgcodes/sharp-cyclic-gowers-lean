import OrdersChartRate

/-! A triple-domain slope estimate in one direction.
The line parameter keeps the completion coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Plane
open Finset
open Cube (pr)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H E G : Type} [Fintype H] [Nonempty H] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {r n m v a b c d : ℕ} {f : H → H → G}
    {x u : H → Coeff r} {D : H × H × H → Prop}

def Fits (π : E →+ G) (n m v : ℕ) (x u : H → Coeff r) (f : H → H → G)
    (D : H × H × H → Prop) :=
  ∀ S : H × H × H → Prop, (∀ z, S z → D z) → eps v ≤ pr S →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*n) ∧
    ∃ A : H × H → Coeff r →+ G, ∃ U : H × H → Coeff r → G,
    ∃ T : H × H × H → Prop, (∀ z, T z → S z) ∧ eps (12307*n) ≤ pr T ∧
      ∀ y i, T (y,i) → Close π (2^m) (q • f i.1 y - (A i (x y)+U i (u y)))

def trade (H : Type) : H × H × H ≃ H × H × H where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def laws (π : E →+ G) (n : ℕ) (x u : H → Coeff r) (f : H → H → G)
    (S : H × H × H → Prop) :=
  ∃ A : H × H → Coeff r →+ G, ∃ U : H × H → Coeff r → G,
  ∃ B : H × H → Coeff r →+ G, ∃ V : H × H → Coeff r → G,
    ∀ s t z, S (t,s,z) →
      Close π (2^n) (f s t - (A (s,z) (x t)+U (s,z) (u t))) ∧
      Close π (2^n) (f s t - (B (t,z) (x s)+V (t,z) (u s)))

omit [Fintype H] [Nonempty H] in
lemma rescale (q : ℕ) (hq : q ≤ 2^n) (A : Coeff r →+ G) (U : Coeff r → G)
    (w : G) (v h : Coeff r) (he : Close π (2^m) (w-(A v+U h))) :
    Close π (2^(n+m)) (q • w - ((q • A) v+(q • U) h)) := by
  have hh := he.nsmul q
  rw [smul_sub,smul_add] at hh
  rw [AddMonoidHom.smul_apply,Pi.smul_apply,pow_add]
  exact hh.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity))

theorem both (h₁ : Fits π a m v x u f D)
    (h₂ : Fits π b m (12307*a) x u (Function.swap f) (D ∘ trade H))
    (S : H × H × H → Prop) (hs : ∀ z, S z → D z) (hp : eps v ≤ pr S) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*a + 12305*b) ∧
    ∃ T : H × H × H → Prop, (∀ z, T z → S z) ∧ eps (12307*b) ≤ pr T ∧
      laws π (12305*a+12305*b+m) x u (fun s t => q • f s t) T := by
  obtain ⟨q,hq,hq',A,U,T,ht,hT,hA⟩ := h₁ S hs hp
  obtain ⟨j,hj,hj',B,V,W,hw,hW,hB⟩ := h₂ (T ∘ trade H)
    (fun _ hz => hs _ (ht _ hz)) (hT.trans_eq (Cube.pr_equiv (trade H) T).symm)
  rw [pow_add]
  refine ⟨q*j,Nat.mul_pos hq hj,Nat.mul_le_mul hq' hj',W ∘ trade H,
    fun z hz => ht z (hw _ hz),hW.trans_eq (Cube.pr_equiv (trade H) W).symm,
    fun e => j • A e,fun e => j • U e,fun e => q • B e,fun e => q • V e,?_⟩
  intro s t z hz
  dsimp only
  rw [mul_smul]
  have hj₀ := hj'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (12305*b) (12305*a)))
  have hq₀ := hq'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (12305*a) (12305*b)))
  constructor
  · rw [smul_comm]
    exact rescale j hj₀ _ _ _ _ _ (hA t (s,z) (hw (s,t,z) hz))
  exact rescale q hq₀ _ _ _ _ _ (hB s (t,z) hz)

#print axioms both
end Cyclic.Orders.Joint.Plane
end
