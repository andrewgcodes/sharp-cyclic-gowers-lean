import OrdersLayersExactFourProjection
import OrdersFibreExactFourNarrowDefs

/-! A single divided list controls the passive variables as well as
the active ones. The only large intermediate list has polynomially
many bits in t, and never enters a cutoff phase. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Sharp (eps)
set_option autoImplicit false
variable {p m r q n t A B C F J : ℕ}

theorem charge_le (B : ℕ) (hn : 1 ≤ n) :
    2 * charge (2^(B*n)) (eps ((2*B+12)*n)) ≤ 1/200 := by
  have hb : (1:ℝ) ≤ 2^(B*n) := one_le_pow₀ (by norm_num)
  have he : eps ((2*B+12)*n) ≤ eps (B*n*2+12) := by
    apply eps_le
    rw [add_mul,mul_assoc 2]
    omega
  have hδ := eps_pos ((2*B+12)*n)
  unfold charge
  push_cast
  calc
    _ ≤ 8 * ((2:ℝ)^(B*n))^2 * eps ((2*B+12)*n) := by
      have h := mul_le_mul_of_nonneg_right hb
        (show (0:ℝ) ≤ 2^(B*n)*eps ((2*B+12)*n) by positivity)
      linarith only [h]
    _ ≤ 8 * ((2:ℝ)^(B*n))^2 * eps (B*n*2+12) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      rw [eps,pow_add,pow_mul (2:ℝ) (B*n) 2]
      field_simp
      norm_num

theorem split_bohr (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) {y : ZMod p} {δ : ℝ}
    (h : Bohr (Fin.append γ χ) δ y) : Bohr γ δ y ∧ Bohr χ δ y := by
  constructor
  · intro i
    simpa only [Fin.append_left] using h (Fin.castAdd r i)
  · intro i
    simpa only [Fin.append_right] using h (Fin.natAdd m i)

theorem narrow [Fact (Nat.Prime p)] (h : NarrowAt J C) (ht : 2 ≤ t)
    (hq : 1 ≤ q) (hq' : q ≤ 2^(B*t^8)) (hp : 2^(J*t^8) < p)
    (hb : B+3 ≤ J) (hF : F ≤ J)
    (hd : m+r ≤ J*t^10) (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) :
    ∃ e ≤ C*t^12, ∃ (V : Fin e → ZMod p) (w : ZMod p → ℝ),
      Kernel V (C*t^8) (C^2*t^8) w ∧
      Divided γ χ (J*t^8) q (eps (F*t^10)) (Bohr V (eps (C*t^8))) := by
  have h₀ : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  have h₁ : 6*q ≤ 2^(J*t^8) := by
    refine (Nat.mul_le_mul (by decide : 6 ≤ 2^3) hq').trans ?_
    rw [← pow_add]
    have hx := Nat.mul_le_mul_right (t^8) hb
    rw [add_mul] at hx
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨e,V,w,he,hw,hy⟩ := h (p := p) ht (by omega : 0 < 6*q)
    (h₁.trans_lt hp) h₁ hd (Fin.append γ χ)
  refine ⟨e,he,V,w,hw,?_⟩
  intro y hgood
  obtain ⟨hbohr,u,hu,_,hc⟩ := hy y hgood
  obtain ⟨hγ,hχ⟩ := split_bohr γ χ hbohr
  obtain ⟨huγ,huχ⟩ := split_bohr γ χ hu
  have hl := eps_le (Nat.mul_le_mul_right (t^10) hF)
  refine ⟨hγ,hχ,Test.vec γ u,⟨u,huγ.mono hl,huχ.mono hl,rfl⟩,?_⟩
  funext i
  simpa only [Test.vec,Pi.smul_apply,smul_eq_mul,Fin.append_left,Nat.cast_mul,
    Nat.cast_ofNat] using hc (Fin.castAdd r i)

theorem Selected.mono [NeZero p] {good : ZMod p → Prop} {f : ZMod p → ℝ} (h : Selected n f good)
    (hle : n ≤ m) : Selected m f good := by
  obtain ⟨g,S,P,hg,hS,hp⟩ := h
  refine ⟨g,S,P,fun i => (hg i).mono hle,(eps_le hle).trans hS,?_⟩
  intro z hz
  obtain ⟨hm,hu⟩ := hp z hz
  exact ⟨(eps_le hle).trans hm,hu⟩

def Narrow : Prop := ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, A ≤ C ∧ NarrowAt A C

#print axioms charge_le
#print axioms narrow
#print axioms Selected.mono
end Cyclic.Orders.NearFour.Exact.Cubic
end
