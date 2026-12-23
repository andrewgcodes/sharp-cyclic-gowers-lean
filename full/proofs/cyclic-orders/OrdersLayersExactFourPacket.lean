import OrdersLayersExactFourReadout
import OrdersLowerExactFourDefs

/-! Passing the exact increment identity to the measured character.
The two errors are compared in turns before taking the exponential. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Gowers
open Sharp (eps)
open Control.Period (phase_norm)
set_option autoImplicit false
variable {p m r d n M k N q : ℕ}
  {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {Z : ZMod p → Vec m}
  {ρ σ δ : ℝ} {T : Tri m} {f : ZMod p → ℝ}
  {s₁ s₂ : ZMod p} {E E' : ZMod p × ZMod p → Prop}

def Divided (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)
    (N q : ℕ) (ρ : ℝ) (good : ZMod p → Prop) : Prop :=
  ∀ y, good y → Bohr γ (eps N) y ∧ Bohr χ (eps N) y ∧
    ∃ l : Vec m, smallActive γ χ ρ l ∧ Test.vec γ y = (6*(q:ℝ)) • l

lemma Bohr_vec {y : ZMod p} (h : Bohr γ (eps N) y) : ‖Test.vec γ y‖ ≤ eps N :=
  (pi_norm_le_iff_of_nonneg (eps_pos _).le).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact h j

lemma vec_congruent (γ : Fin m → ZMod p) (y : ZMod p) : Congruent γ y (Test.vec γ y) :=
  fun _ => center_congruent _

lemma tracked_turns {V : Vec m → ℝ} {ξ y : ZMod p} (h : Tracks γ χ (2^n) V ξ)
    (hn : n+8 ≤ N) (hy : Bohr γ (eps N) y) (hy' : Bohr χ (eps N) y) :
    Turns (1/200) ((ξ.val:ℝ)*y.val/p - V (Test.vec γ y)) := by
  obtain ⟨i,hi⟩ := h y _ _ (vec_congruent γ y) (vec_congruent χ y)
  refine ⟨i,hi.trans ?_⟩
  have hh := (max_le (Bohr_vec hy) (Bohr_vec hy')).trans (eps_le hn)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
  rw [eps,pow_add]
  field_simp
  norm_num

lemma phase_error {a b : ℝ} (h : Turns (1/200+1/200) (a-b)) :
    ‖e b - e a‖ ≤ 1/10 := by
  obtain ⟨i,hi⟩ := h
  rw [← e_int b i,norm_sub_rev]
  refine (phase_lip _ _).trans ?_
  rw [← sub_sub]
  linarith

theorem packet_increment {x a b : State m} {l : Vec m} {y ξ : ZMod p}
    (symm : ∀ u v w, T u v w = T u w v)
    (ha : Blocks (smallActive γ χ σ) M a.2) (hb : Blocks (smallActive γ χ σ) M b.2)
    (h₁ : SkewAt γ χ T q ρ σ δ a.1) (h₂ : SkewAt γ χ T q ρ σ δ b.1)
    (h₃ : ∀ z, smallActive γ χ σ z → SkewAt γ χ T q ρ σ δ z)
    (hd : 0 ≤ δ) (he : 2*charge M δ ≤ 1/200)
    (hl : smallActive γ χ ρ l) (hl' : Test.vec γ y = (6*(q:ℝ)) • l)
    (htrack : Turns (1/200) ((ξ.val:ℝ)*y.val/p - T (Test.vec γ y) a.1 b.1)) :
    Turns (1/200+1/200) ((ξ.val:ℝ)*y.val/p - increment T (Test.vec γ y) x a b) := by
  have hv : Vary T q δ (smallActive γ χ σ) l a.1 b.1 :=
    fun u hu => ⟨h₁ _ _ hl hu,h₂ _ _ hl hu,fun z hz => h₃ z hz _ _ hl hu⟩
  have hc := (increment_bound symm x ha hb hd hv).mono he
  rw [← hl'] at hc
  simpa only [sub_add_sub_cancel] using htrack.add hc

variable [NeZero p]

theorem packet (hpack : Packet n f γ χ Z T s₁ s₂ E)
    (A : Charts d M γ χ Z (smallActive γ χ σ))
    (hs : ∀ h, E' h → E h) (he : eps k ≤ Cube.pr E')
    (h₁ : ∀ h, E' h → SkewAt γ χ T q ρ σ δ (edge Z s₁ h.1))
    (h₂ : ∀ h, E' h → SkewAt γ χ T q ρ σ δ (edge Z s₂ h.2))
    (h₃ : ∀ z, smallActive γ χ σ z → SkewAt γ χ T q ρ σ δ z)
    (hd : 0 ≤ δ) (hsmall : 2*charge M δ ≤ 1/200)
    (hn : n+8 ≤ N) (hk : k+d*4 ≤ N)
    {good : ZMod p → Prop} (hg : Divided γ χ N q ρ good) : Selected N f good := by
  obtain ⟨i,hi⟩ := select_labels A s₁ s₂ he
  let P := fun h : ZMod p × ZMod p =>
    Tracks γ χ (2^n) (fun u => T u (edge Z s₁ h.1) (edge Z s₂ h.2))
  refine ⟨family A T i,fun z => E' z.1 ∧ hits A s₁ s₂ z.1 z.2 i,P,
    fun j => (family_guarded A T i j).mono (by omega),(eps_le hk).trans hi,?_⟩
  rintro ⟨h,x⟩ ⟨hh,hx⟩
  obtain ⟨hu,hm⟩ := mixed_hits A T hx
  refine ⟨(eps_le (by omega : n ≤ N)).trans (hpack.measured h (hs h hh)),hu,?_⟩
  intro ξ hξ y hy
  obtain ⟨hγ,hχ,l,hl,hl'⟩ := hg y hy
  have htr := tracked_turns (V := fun u => T u (edge Z s₁ h.1) (edge Z s₂ h.2))
    (γ := γ) (χ := χ) (ξ := ξ) hξ hn hγ hχ
  have ha := h₁ h hh
  have hb := h₂ h hh
  rw [← A.ray_fst s₁ h.1] at ha htr
  rw [← A.ray_fst s₂ h.2] at hb htr
  have hphi := packet_increment (x := A.base x) hpack.symm
    (A.blocks s₁ h.1) (A.blocks s₂ h.2) ha hb h₃ hd hsmall hl hl' htr
  have hstep := hm y (hγ.mono (eps_le (by omega))) (hχ.mono (eps_le (by omega)))
  change ‖mixed (family A T i) h (x+y) - mixed (family A T i) h x * chi ξ y‖ ≤ _
  rw [hstep,← mul_sub,norm_mul,hu,one_mul,chi_val]
  exact phase_error hphi

#print axioms packet_increment
#print axioms packet
end Cyclic.Orders.NearFour.Exact.Cubic
end
