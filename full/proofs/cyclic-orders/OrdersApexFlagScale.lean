import OrdersApexFlagError
import OrdersFlagBoxDefs
import OrdersFibreFlag

/-! First fix the outer radius and the number of short blocks. The
skew accuracy only then determines the narrow first-slot radius. -/
noncomputable section
namespace Cyclic.Orders.Flag.Assembly
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m d n r q M B t J C F : ℕ}

lemma eps_scaled (n : ℕ) : (2:ℝ)^n * eps (n+8) ≤ 1/200 := by
  rw [eps,pow_add]
  field_simp
  norm_num

def accuracy (r B : ℕ) := (r+r+(r+1).factorial)+B*r+8

theorem error_small (r B : ℕ) (hn : 1 ≤ n) :
    cost r (2^(B*n)) (eps (accuracy r B*n)) ≤ 1/200 := by
  let a := r+r+(r+1).factorial
  let e := a+B*n*r
  have he : e+8 ≤ accuracy r B*n := by
    have h := Nat.le_mul_of_pos_right (a+8) hn
    rw [Nat.add_mul] at h
    change a+B*n*r+8 ≤ (a+B*r+8)*n
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm B r n]
    omega
  have h1 : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have h2 : ((r+1).factorial:ℝ) ≤ 2^(r+1).factorial := by
    exact_mod_cast (Nat.lt_two_pow_self (n := (r+1).factorial)).le
  have hbound : (r:ℝ) * 2^r * (r+1).factorial ≤ 2^a := by
    unfold a
    rw [pow_add,pow_add]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
      (Nat.cast_nonneg _) (by positivity)
  unfold cost
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← mul_assoc,← mul_assoc,← mul_assoc]
  have hprod : (r:ℝ) * 2^r * (r+1).factorial * 2^(B*n*r) ≤ 2^e := by
    unfold e
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hbound (by positivity)
  exact (mul_le_mul hprod (eps_le he) (eps_pos _).le (by positivity)).trans (eps_scaled _)

def Divided (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (r n q : ℕ)
    (ρ : ℝ) (good : ZMod p → Prop) : Prop :=
  ∀ y, good y → Bohr γ (eps n) y ∧ Bohr χ (eps n) y ∧
    ∃ l : Vec m, smallActive γ χ ρ l ∧
      centered γ y = (((r+1).factorial*q:ℕ):ℝ) • l

lemma split (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) {y : ZMod p} {δ : ℝ}
    (h : Bohr (Fin.append γ χ) δ y) : Bohr γ δ y ∧ Bohr χ δ y := by
  constructor
  · intro i
    simpa only [Fin.append_left] using h (Fin.castAdd d i)
  intro i
  simpa only [Fin.append_right] using h (Fin.natAdd m i)

theorem divide [Fact (Nat.Prime p)] (h : NarrowAt r J C) (ht : 2 ≤ t)
    (hq : 1 ≤ q) (hq' : q ≤ 2^(B*t^2)) (hp : 2^(J*t^2) < p)
    (hb : B+(r+1).factorial ≤ J) (hf : F ≤ J)
    (hd : m+d ≤ J*t^(r+1)) (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) :
    ∃ e ≤ C*t^(2*r), ∃ (V : Fin e → ZMod p) (w : ZMod p → ℝ),
      Kernel V (C*t^2) (C^2*t^2) w ∧
      Divided γ χ r (J*t^2) q (eps (F*t^(r+1))) (Bohr V (eps (C*t^2))) := by
  have ht' : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  have hQ : (r+1).factorial*q ≤ 2^(J*t^2) := by
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le hq').trans ?_
    rw [← pow_add]
    have h₁ := Nat.mul_le_mul_right (t^2) hb
    rw [add_mul] at h₁
    have h₂ := Nat.le_mul_of_pos_right (r+1).factorial ht'
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨e,V,w,he,hw,hy⟩ := h (p := p) ht (Nat.mul_pos (Nat.factorial_pos _) hq)
    (hQ.trans_lt hp) hQ hd (Fin.append γ χ)
  refine ⟨e,he,V,w,hw,?_⟩
  intro y hgood
  obtain ⟨hb',u,hu,_,hc⟩ := hy y hgood
  obtain ⟨hγ,hχ⟩ := split γ χ hb'
  obtain ⟨huγ,huχ⟩ := split γ χ hu
  have hl := eps_le (Nat.mul_le_mul_right (t^(r+1)) hf)
  refine ⟨hγ,hχ,centered γ u,⟨u,huγ.mono hl,huχ.mono hl,rfl⟩,?_⟩
  funext i
  simpa only [centered,Pi.smul_apply,smul_eq_mul,Fin.append_left] using hc (Fin.castAdd d i)

#print axioms error_small
#print axioms divide
end Cyclic.Orders.Flag.Assembly
end
