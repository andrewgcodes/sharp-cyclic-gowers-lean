import OrdersApexClock
import OrdersApexTwo
import ControlPeriodTransfer

/-! Making the specified period minimal always costs at most one
dimension. It leaves the readout bound and each correlation unchanged.
The normalized theorem at order two follows from a single character. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil Gowers
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

def WithoutLeast (s e : ℕ) (normalized : Bool) : Prop :=
  ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
    ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → ∀ f : ZMod N → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^e ∧
        ∃ G : Model d, G.step = s-1 ∧ G.Realized ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
          LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (normalized = true → ∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

def LeastTarget (s e : ℕ) (normalized : Bool) : Prop :=
  ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
    ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → ∀ f : ZMod N → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^e ∧
        ∃ G : Model d, G.step = s-1 ∧ G.Realized ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧
          (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
          LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (normalized = true → ∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

variable {s e : ℕ} {b : Bool}

theorem WithoutLeast.upgrade (hs : 2 ≤ s) (h : WithoutLeast s e b) : LeastTarget s e b := by
  obtain ⟨C,B,_,hB,H⟩ := h
  refine ⟨C+1,B,by omega,hB,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hk,hr,a,ha,F,L,hL,hf',hl,_,hn,hc⟩ := H N δ hδ f hf hu
  obtain ⟨d',hd',K,hK,hr',g,hg,ht,π,hπ,he⟩ := Model.add_clock hs hk hr ha
  have hl' : LipschitzWith L (F ∘ π) := by simpa using hl.comp hπ
  have h1 : δ ≤ 1 := hu.trans (U_one_bound _ hf)
  refine ⟨d',?_,K,hK,hr',g,hg,ht,F ∘ π,L,hL,fun x => hf' _,hl',K.word_lipschitz hl',
    fun hb x => hn hb _,?_⟩
  · rw [hd',Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hd (one_le_pow₀ (Control.Period.choose_scale hδ h1).1)
  simp only [Function.comp_apply,he]
  exact (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith) (Nat.le_succ _)).trans hc

theorem LeastTarget.target (h : LeastTarget s e b) : Target s e b := by
  obtain ⟨C,B,hC,hB,H⟩ := h
  refine ⟨C,B,hC,hB,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hk,hr,a,ha,ht,hF⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hk,hr,a,ha,fun _ => ht,hF⟩

theorem Target.exact_period (hs : 2 ≤ s) (h : Target s e b) : LeastTarget s e b := by
  apply WithoutLeast.upgrade hs
  obtain ⟨C,B,hC,hB,H⟩ := h
  refine ⟨C,B,hC,hB,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hk,hr,a,ha,_,hF⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hk,hr,a,ha,hF⟩

theorem WithoutLeast.target (hs : 2 ≤ s) (h : WithoutLeast s e b) : Target s e b :=
  (h.upgrade hs).target

theorem combined_two : Combined 2 := by
  apply WithoutLeast.target (s := 2) le_rfl
  refine ⟨4,fun _ => 1,by decide,fun _ => le_rfl,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨a,ha⟩ := U2_correlation hf
  have hc : δ^2 ≤ corr f (chi (-a)) := by
    simpa only [corr,chi_neg_left,hat] using (pow_le_pow_left₀ hδ.le hu 2).trans ha
  obtain ⟨d,hd,G,hk,hr,hp,u,hl,F,hF,he⟩ :=
    Transfer.character (s := 2) (D := 1) le_rfl le_rfl le_rfl (-a)
  let z : ℂ := (((1+8:ℝ)⁻¹:ℝ):ℂ)
  have hz : ‖z‖ = (1:ℝ)/9 := by norm_num [z]
  have hd' := hF.scale z
  have hL : 0 ≤ ‖z‖*8 := by positivity
  obtain ⟨A,hA,hb,hLip⟩ := hd'.quotient hL
  refine ⟨d,?_,G,hk,G.realized hr hp,G.ofVec u,(G.linear_iff _).mp hl,
    A,⟨‖z‖*8,hL⟩,?_,?_,hLip,G.word_lipschitz hLip,?_,?_⟩
  · norm_num
    exact_mod_cast (by omega : d ≤ 4)
  · change ‖z‖*8 ≤ 1
    rw [hz]
    norm_num
  · intro x
    exact (hb x).trans (by rw [hz]; norm_num)
  · intro _ x
    change ‖A x‖ + ‖z‖*8 ≤ 1
    exact (add_le_add_left (hb x) _).trans (by rw [hz];norm_num)
  have heq : (𝔼 x, f x * conj (A (QuotientGroup.mk (G.ofVec u ^ x.val)))) =
      conj z * (𝔼 x, f x * chi (-a) x) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    rw [← G.ofVec_pow]
    change f x * conj (A (G.project (G.orbit u x))) = _
    rw [hA,map_mul,he,mul_left_comm]
  rw [heq,norm_mul,Complex.norm_conj,hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1/9))
  have h1 := hu.trans (U_one_bound 2 hf)
  have hsq : δ^4 ≤ δ^2 := pow_le_pow_of_le_one hδ.le h1 (by decide)
  rw [div_pow]
  linarith [sq_nonneg δ]

#print axioms WithoutLeast.upgrade
#print axioms Target.exact_period
#print axioms WithoutLeast.target
#print axioms combined_two
end Cyclic.Orders.Goal
end
