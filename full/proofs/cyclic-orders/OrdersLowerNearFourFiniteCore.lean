import OrdersLowerNearFourFiniteDefs
import OrdersLowerNearFourWord
import OrdersBracketNearFourPrefix
import OrdersFibreNearFourEnergyDefs
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! Select a prefix with a popular gentle update, amplify it to a
common set with uniform control, and use Fourier separation there.
Conditioning on the initial event costs only its original exponent. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Observation
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n A : ℕ} {G : Type} [AddCommGroup G]

lemma diff_small [DecidableEq G] {S : Finset G} (hs : S.Nonempty)
    (hd : (S+S).card ≤ 2^n*S.card) (ha : 2 ≤ A) :
    (S-S).card ≤ 2^(A*n)*S.card := by
  refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr hs)
  refine (ruzsa_triangle_inequality_sub_add_add S S S).trans ((Nat.mul_le_mul hd hd).trans ?_)
  rw [mul_mul_mul_comm,← pow_add,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by rw [← two_mul]; exact Nat.mul_le_mul_right _ ha))

lemma uncondition {I : Type} [Fintype I] (p : Law I) (E U : I → Prop)
    (he : eps n ≤ p.probability E) {B : ℕ}
    (hu : eps (B*n) ≤ (p.given E).probability U) (ha : 1+B ≤ A) :
    eps (A*n) ≤ p.probability (fun z => E z ∧ U z) := by
  rw [p.joint_given E ((eps_pos _).trans_le he) U]
  refine (eps_le (Nat.mul_le_mul_right n ha)).trans ?_
  rw [add_mul,one_mul,eps,pow_add,← one_mul (1:ℝ),← div_mul_div_comm]
  exact mul_le_mul he hu (eps_pos _).le ((eps_pos _).trans_le he).le

theorem assemble (h : Sampled) (hamp : Amplify) : FiniteShared := by
  obtain ⟨ε,he₀,he₁,a,ha,hamp'⟩ := hamp
  obtain ⟨C,d,hC,hd,hbatch⟩ := h a ha
  obtain ⟨A,hA,hprefix⟩ := Kernel.prefix_lemma C (by omega) ε he₀ he₁
  obtain ⟨B,hB,hamp''⟩ := hamp' (C+A) (by omega)
  obtain ⟨W,hW,hsep⟩ := fourier_word d hd
  obtain ⟨n₀,h₀⟩ := hbatch A hA
  let U := 1+B+W
  refine ⟨U,max 10 n₀,by unfold U;omega,?_⟩
  intro n hn hn' G I J X Y _ _ _ _ hg S hs hsum p q E he u v hu hv
  have hlog := hg.trans (cubic_le (le_of_max_le_left hn'))
  obtain ⟨m,hm,H⟩ := h₀ n hn (le_of_max_le_right hn')
  obtain ⟨Ω,hΩ,μ,F,R,hR,hdom,hkl,hh⟩ := H hg hlog S hs hsum p q E he u v hu hv
  let ν := (p.prod q).given E
  let B₀ := narrow (d*n) (alphabet S u v)
  let P := accepted (a*n) B₀
  obtain ⟨D,hD,hsize,hpr⟩ := hprefix n m hn hm ν μ F R hR hdom hkl
    (S-S) P S.card (card_pos.mpr hs) (diff_small hs hsum hC) hh
  let K := fun z => (1-ε)*D.card ≤ ((D.filter (P z)).card:ℝ)
  have hmass : eps ((C+A)*n) ≤ ν.probability K :=
    (eps_le (Nat.mul_le_mul_right n (Nat.le_add_left _ _))).trans hpr
  have hD' : S.card ≤ 2^((C+A)*n)*D.card :=
    hsize.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (Nat.le_add_right _ _))))
  have hgentle (i) (hi : K i) : (1-ε)*D.card ≤
      ((D.filter (fun y => ∀ w, B₀ i w → ‖y w-1‖ ≤ eps (a*n))).card:ℝ) := by
    refine le_trans hi (Nat.cast_le.mpr (card_le_card ?_))
    exact fun y hy => mem_filter.mpr (mem_filter.mp hy)
  obtain ⟨T,hT,ht,E',_,hE',hstrong⟩ := hamp'' hn hlog S D hs hsum hD hD' ν K B₀ hmass hgentle
  have huB : 2^(B*n) ≤ (2:ℕ)^(U*n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (by unfold U;omega))
  refine ⟨T,hT,ht.trans (Nat.mul_le_mul_right _ huB),fun z => E z ∧ E' z,
    fun z hz => hz.1,uncondition _ _ _ he hE' (by unfold U;omega),?_⟩
  intro z hz x hx y hy
  have hz₀ := alphabet_zero S hs u v z
  have hsmall := hsep hn hlog (alphabet S u v z) hz₀ (alphabet_neg S u v z)
    (x-y) (hstrong z hz.2 x hx y hy)
  exact nsmul_subset_nsmul_right hz₀ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right n (by unfold U;omega))) hsmall

#print axioms assemble
end Cyclic.Orders.NearFour.Observation
end
