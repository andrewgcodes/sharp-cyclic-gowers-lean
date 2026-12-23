import OrdersDropExactFourFactor
import OrdersDropExactFourBudget
import OrdersOrderedNearFourBand
import OrdersDropProb

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Kernel
open Module
open U3.Short (Inside box box_finite asMem asMem_val K mem_K)
variable {ι : Type} [Fintype ι] {R : ℝ} {p m r n d : ℕ} {a : ι} {L : Submodule ℤ (ι → ℤ)}

variable {c A : ℕ} [Fact (Nat.Prime p)]

open U3.Denom

lemma centered (β : Vec d) (s : Fin d → ℤ) (x : ZMod p) (i : Fin d) :
    ∃ m : ℤ, m.natAbs ≤ 2 ∧
      Int.fract (affine β s x i) = Int.fract (β i) + (center ((s i:ZMod p)*x) + m) := by
  obtain ⟨a,ha⟩ := GraphLift.band_char β s i x
  obtain ⟨b,hb⟩ := center_congruent ((s i:ZMod p)*x)
  have hm : (↑(a-b):ℝ) = GraphLift.band β s x i - center ((s i:ZMod p)*x) := by
    rw [Int.cast_sub,ha]; linarith
  refine ⟨a-b,?_,?_⟩
  · have h : |(↑(a-b):ℝ)| ≤ 2 := by
      rw [hm]
      have hu := center_bound ((s i:ZMod p)*x)
      exact (abs_sub _ _).trans (by linarith only [GraphLift.band_bound β s x i,hu])
    rw [←U3.Short.natAbs_real] at h
    exact_mod_cast h
  · rw [hm,GraphLift.band]; abel

lemma split (hn : 2 ≤ n) (W : Fin r → ℕ) (b v : Fin r → ZMod p) (α : Fin r → ℝ)
    (C : ℝ) (z : ZMod p → Fin r → ℤ) :
    ∃ (a : Fin (dim n W) → ZMod p) (γ : Fin (dim n W) → ℝ) (c' : ℝ)
      (m : ZMod p → Fin (dim n W) → ℤ),
      (∀ x i, (m x i).natAbs ≤ 2^(n+1)) ∧
      ∀ x, (∀ i, (z x i).natAbs ≤ p*W i) → (∀ i, (z x i:ZMod p) = b i + v i*x) →
        (C + ∑ i, α i * (z x i:ℝ))/p =
          c' + ∑ i, γ i * (center (a i*x) + m x i) := by
  let β := U3.Denom.low n W b
  let s := slope n W v
  let γ := U3.Denom.coeff n W α
  choose h hh he using fun (x : ZMod p) i => centered β s x i
  refine ⟨fun i => s i,γ,C/p - ∑ i, α i * W i + ∑ j, γ j * Int.fract (β j),
    fun x i => h x i + digits n p W (z x) i,fun x i => ?_,fun x hz hs => ?_⟩
  · refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (hh x i) (digits_bound _ _ _ _ _)).trans ?_)
    have h₂ : 2 ≤ 2^n := le_self_pow₀ (by decide) (by omega)
    rw [pow_succ]
    omega
  · rw [U3.Denom.readout hn W b v α _ x hz hs C]
    rw [add_assoc (C/p - _),←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show Int.fract (affine (U3.Denom.low n W b) (slope n W v) x i) = _ from he x i,Int.cast_add]
    unfold β s γ
    ring

def readCost (A c : ℕ) := total A c + 2*c+c+2

lemma coordinates (hn : 2 ≤ n) (hd : d ≤ A*n^2)
    (D : ZMod p → Prop) (hdens : eps (c*n) ≤ pr D)
    (u : ZMod p → ι → ℤ) (ha : ∀ x, D x → (u x a : ZMod p) = x)
    (hl : ∀ x, D x → ∀ y, D y → u x-u y ∈ L)
    (hu : ∀ x, D x → ∀ y, D y → Inside R (u x-u y)) (hR : 0 < R)
    (hr : finrank ℤ L ≤ c*(n+d))
    (hc : (box (K p a L) R).ncard ≤ 2^(c*n*(n+d))) (j : ι) :
    Coordinates (readCost A c*n) (readCost A c*(n+d)) D (fun x => (u x j:ℝ)) := by
  let C := readCost A c
  have h₁ : c*n+1 ≤ C*n := by unfold C readCost; rw [add_mul,add_mul]; omega
  have h₂ : n+1 ≤ C*n := by unfold C readCost; rw [add_mul,add_mul]; omega
  obtain ⟨o,ho⟩ := Cube.pr_exists ((show 0 < eps (c*n) by unfold eps; positivity).trans_le hdens)
  by_cases h : 2^(c*n+1) ≤ p
  · obtain ⟨f,W,hf,hf',hw,ht⟩ := get_widths p hn hR hd hr hc
    let L' := generated p a L ((2:ℝ)^(c*n+1)*R)
    let V : L' →ₗ[ℤ] ℝ := (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap.comp
      ((LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ).comp L'.subtype)
    obtain ⟨α,hα⟩ := Extract.readout f hf V
    obtain ⟨z,b,v,c',hz,hb,he⟩ := rawCoordinates D hdens h u ha hl hu hR j o ho f W ht α hα
    obtain ⟨A',γ,u',m,hm,hu'⟩ := split hn W b v α c' z
    have hdim : dim n W ≤ C*(n+d) := by
      refine (Extract.dim_bound hn W hw).trans ?_
      unfold C readCost
      rw [add_mul,add_mul,add_mul,mul_assoc 2]
      omega
    exact ⟨D,fun _ hx => hx,(Drop.emono (by omega : c*n ≤ C*n)).trans hdens,
      _,hdim,A',γ,u',m,fun x i => (hm x i).trans (Nat.pow_le_pow_right (by decide) h₂),
      fun x hx => (he x hx).trans (hu' x (hz x hx) (hb x hx))⟩
  · refine ⟨fun x => x = o,fun _ hx => hx.symm ▸ ho,?_,0,Nat.zero_le _,Fin.elim0,Fin.elim0,
      (u o j:ℝ),fun _ => Fin.elim0,fun _ i => Fin.elim0 i,?_⟩
    · refine (GraphLift.len_pr (S:={o}) (n:=C*n)).mpr ?_ |>.trans (Cube.pr_mono fun x hx => mem_singleton.mp hx)
      rw [len,card_singleton,Nat.cast_one,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast ((le_of_not_ge h).trans (Nat.pow_le_pow_right (by decide) h₁))
    · rintro x rfl
      simp

#print axioms coordinates
end Kernel
end Cyclic.Orders.NearFour.Exact
end
