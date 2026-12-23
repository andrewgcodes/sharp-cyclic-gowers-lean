import OrdersReturnNearFourRecovery

/-! Restore the original sparse assignment by translating only the
first label. Neither agreement nor membership in the original domain
is required at the translated argument. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

variable {F q : ZMod p → ZMod p → ℝ} {D : ZMod p × ZMod p → Prop}

def Recovery : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p j m d : ℕ} [Fact (Nat.Prime p)], j ≤ A*n → m ≤ A*n →
    ∀ {F q : ZMod p → ZMod p → ℝ} {D : ZMod p × ZMod p → Prop},
    Palette j F → Matched m d F → Separate D q →
    eps (A*n) ≤ pr (fun y => D y ∧ F y.1 y.2 = q y.1 y.2) → ExactOn (C*n) d D q

theorem recover (ht : TaggedLifts) (hg : GraphLifts) : Recovery := by
  intro A ha
  obtain ⟨K,hK,hk⟩ := ht (A+A) (by omega)
  let B := 4*A+K
  obtain ⟨C,hC,hc⟩ := vertical hg B (by unfold B; omega)
  refine ⟨A+C+K,by omega,?_⟩
  intro n hn p j m d _ hj hm F q D P M hq hd
  obtain ⟨h,i,v,hE⟩ := aligned P M hd
  have hreg : Regular ((A+A)*n) (F h - P.P i) := by
    rw [add_mul]
    apply GraphLift.ordered_regular.mpr
    exact ((GraphLift.ordered_regular.mp (P.reg h)).sub
      (GraphLift.ordered_regular.mp (P.regular i))).mono (by omega)
  obtain ⟨s,Y,V,f,hy,hf,hv⟩ := hk n hn _ hreg
  have hb : B*n = 4*(A*n)+K*n := by unfold B; ring
  obtain ⟨tag,htag⟩ := merge_tag P M h f hf (by omega : m+K*n+j ≤ B*n)
  obtain ⟨S,y,r,Z,U,c,hs,hz,he⟩ := hc hn hq (fun _ h => h.1)
    ((eps_le (by omega : A*n+m+j+m ≤ B*n)).trans hE) tag
  have hcost : (A+C+K)*n = A*n+C*n+K*n := by simp only [add_mul]
  have hm' : m ≤ (A+C+K)*n := by omega
  refine ⟨S,fun z hh => (he z.1 z.2 hh).1.1,(eps_le (by omega)).trans hs,_,_,
    fun a => Fin.append (M.Z a) (Z a),fun x => Fin.append (M.Y x) (Y x),
    M.U,insertions M.P v (-M.Y y) U V (c - V (Y y)),
    fun j => insertions (M.Q j) v (-M.Y y) (0 : Vec r →ₗ[ℝ] ℝ) (0 : Vec s →ₗ[ℝ] ℝ) 0,
    lift_up (join_lifts M.hz hz) (by omega),lift_up (join_lifts M.hy hy) (by omega),?_⟩
  intro a x ha
  obtain ⟨⟨_,hx,ha',hi,haZ⟩,⟨_,hy',_⟩,ht,hq'⟩ := he a x ha
  obtain ⟨ht',hf',hD⟩ := htag _ _ _ ht
  obtain ⟨e,hb',he',hr⟩ := M.rep _ ha' x y ht'
  rw [haZ] at he' hr
  refine ⟨e,fun i => (hb' i).trans (pow_le_pow_right₀ (by norm_num) hm'),?_,?_⟩
  · intro i
    simpa only [eval_insertions,LinearMap.zero_apply,add_zero,sub_eq_add_neg] using he' i
  · rw [eval_insertions,← sub_eq_add_neg,← hx]
    change P.key (a-h) h = i at hi
    unfold discrepancy at hD
    simp only [hi,sub_add_cancel,Pi.add_apply,Pi.sub_apply] at hD
    have h₁ := hv x
    have h₂ := hv y
    simp only [Pi.sub_apply] at h₁ h₂
    linarith only [hD,h₁,h₂,hf',hr,hy',hq']

#print axioms recover
end PairProof
end Cyclic.Orders.NearFour
end
