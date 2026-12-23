import OrdersLayersExactFourGoal
import OrdersLayersExactFourPacket
import OrdersOrderedNearFour

/-! Fix the second-slot radius before choosing the skew accuracy.
The chart complexity can then be enlarged without changing the
block count or allowing a larger displacement. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Sharp (eps)
set_option autoImplicit false
variable {p m r u d N n M : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {W : ℝ} {Z : ZMod p → Vec m}

def increase (P : Projection γ χ u d ((2:ℝ)^n) W M) (h : n ≤ N) :
    Projection γ χ u d ((2:ℝ)^N) W M where
  extra := P.extra
  R := P.R
  proj := P.proj
  act := P.act
  basis := P.basis
  dual := P.dual
  extra_integer := P.extra_integer
  extra_bound x := (P.extra_bound x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (norm_nonneg x))
  proj_bound x := (P.proj_bound x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (norm_nonneg x))
  act_bound x := (P.act_bound x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (norm_nonneg x))
  basis_bound i := (P.basis_bound i).trans (pow_le_pow_right₀ (by norm_num) h)
  reconstruct := P.reconstruct
  dual_basis := P.dual_basis
  small y l v hl hv hs := P.small y l v hl hv
    (hs.trans (by simpa only [one_div] using
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^n) (pow_le_pow_right₀ (by norm_num) h))))
  blocks := P.blocks

lemma grid_increase [NeZero p] (h : StableGrid n Z) (hle : n ≤ N) : StableGrid N Z := by
  obtain ⟨E,hE,he⟩ := h
  exact ⟨E,(eps_le hle).trans hE,fun x hx y hy v hv h' =>
    he x hx y hy v hv (h'.trans (eps_le hle))⟩

lemma active_increase {x : Vec m} {W' : ℝ} (h : smallActive γ χ W x) (hle : W ≤ W') :
    smallActive γ χ W' x := by
  obtain ⟨y,hy,hχ,rfl⟩ := h
  exact ⟨y,hy.mono hle,hχ.mono hle,rfl⟩

theorem prepare (project : Project) (build : BuildCharts) (A S : ℕ) (hA : 1 ≤ A) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ t : ℕ, 2 ≤ t →
      ∀ {p m r : ℕ} [NeZero p] {f : ZMod p → ℝ} {γ : Fin m → ZMod p}
        {χ : Fin r → ZMod p} {Z : ZMod p → Vec m} {T : Tri m}
        {s₁ s₂ : ZMod p} {E : ZMod p × ZMod p → Prop},
        r ≤ A*t^10 → Packet (A*t^8) f γ χ Z T s₁ s₂ E →
        Nonempty (Charts (100*((A+B)*t^8)) (2^(B*t^10)) γ χ Z
          (smallActive γ χ (eps ((A+S)*t^8)))) := by
  obtain ⟨B,hB,hproj⟩ := project (A+S) (by omega)
  refine ⟨B,hB,?_⟩
  intro t ht p m r _ f γ χ Z T s₁ s₂ E hr h
  have hm := h.lifts.size.trans (Nat.mul_le_mul_right (t^8) (Nat.le_add_right A S))
  have hr' := hr.trans (Nat.mul_le_mul_right (t^10) (Nat.le_add_right A S))
  obtain ⟨u,hu,q,hq,⟨P⟩⟩ := hproj t ht hm hr' γ χ h.clock
  have hA' := Nat.mul_le_mul_right (t^8) (Nat.le_add_right A B)
  have hB' := Nat.mul_le_mul_right (t^8) (Nat.le_add_left B A)
  have hn : 2 ≤ (A+B)*t^8 :=
    ht.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) t).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  exact build hn (hu.trans hB') (hq.trans hB') (increase P hB')
    (h.lifts.mono hA') (grid_increase h.stable hA') h.char

#print axioms prepare
end Cyclic.Orders.NearFour.Exact.Cubic
end
