import OrdersShortRationalDensity

/-! A rational ideal centralizing the second layer has central internal
commutators. Conjugating its two arguments only changes them by elements
which commute with the entire ideal. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

namespace Promotion

section
variable {A : Type} [Group A] {x y a b : A}

lemma shifted_comm (hax : Commute a x) (hay : Commute a y) (hbx : Commute b x)
    (hby : Commute b y) (hab : Commute a b) : ⁅a*x,b*y⁆ = ⁅x,y⁆ := by
  have h₁ : a*x*(b*y) = x*y*(a*b) := by
    rw [hax.eq,hby.eq,hay.mul_mul_mul_comm]
  have h₂ : b*y*(a*x) = y*x*(a*b) := by
    rw [hby.eq,hax.eq,hbx.mul_mul_mul_comm,hab.symm.eq]
  have he (u v : A) : ⁅u,v⁆ = u*v*(v*u)⁻¹ := by rw [commutatorElement_def,mul_inv_rev,mul_assoc]
  rw [he,h₁,h₂,he,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

lemma comm_center (H V : Subgroup A)
    (ha : ∀ x ∈ H, ∀ z : A, ⁅x,z⁆ ∈ H)
    (hb : ∀ x z : A, ⁅x,z⁆ ∈ V)
    (hc : ∀ x ∈ H, ∀ y ∈ V, Commute x y)
    (hx : x ∈ H) (hy : y ∈ H) : ⁅x,y⁆ ∈ Subgroup.center A := by
  rw [Subgroup.mem_center_iff]
  intro z
  let u := ⁅x,z⁆⁻¹
  let v := ⁅y,z⁆⁻¹
  have hu : u ∈ V := V.inv_mem (hb _ _)
  have hv : v ∈ V := V.inv_mem (hb _ _)
  have he (b : A) : MulAut.conj z b = ⁅b,z⁆⁻¹*b := by
    rw [MulAut.conj_apply,commutatorElement_def]
    group
  have h : MulAut.conj z ⁅x,y⁆ = ⁅x,y⁆ := by
    rw [map_commutatorElement,he,he]
    exact shifted_comm (hc x hx u hu).symm (hc y hy u hu).symm
      (hc x hx v hv).symm (hc y hy v hv).symm (hc u (H.inv_mem (ha _ hx _)) v hv)
  rw [MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.mp h

end
end Promotion

namespace Model
variable (G)

def CentralizesSecond (K : Submodule ℚ (VecQ d)) : Prop :=
  ∀ x y, G.log x ∈ realSpace K → G.level 2 y → G.mul x y = G.mul y x

theorem central_comm (hK : G.ideal K) (hc : G.CentralizesSecond K)
    {x y : Vec d} (hx : G.log x ∈ realSpace K) (hy : G.log y ∈ realSpace K) :
    G.ofVec (G.comm x y) ∈ Subgroup.center G.Point := by
  rw [G.comm_eq]
  refine Promotion.comm_center hK.subgroup (G.filtration 2) ?_ ?_ ?_ hx hy
  · intro a ha z
    obtain ⟨a,rfl⟩ := G.ofVec.surjective a
    obtain ⟨z,rfl⟩ := G.ofVec.surjective z
    rw [← G.comm_eq,hK.mem_subgroup]
    exact hK.comm_log ha z
  · intro a z
    exact Subgroup.commutator_le.mp (G.filtration_comm 1 1) a (G.level_one a) z (G.level_one z)
  · intro a ha b hb
    exact hc (G.ofVec.symm a) (G.ofVec.symm b) ha hb

theorem comm_rat {x y : Vec d} (hx : rationalPoint x) (hy : rationalPoint y) :
    rationalPoint (G.comm x y) := by
  have hi {a : Vec d} (ha : rationalPoint a) : rationalPoint (G.inv a) := by
    have hh := (rationalPoint_of_integral (integral_zero (d := d))).sub (G.log_rat ha)
    rw [zero_sub] at hh
    simpa only [G.exp_neg,G.exp_log] using G.exp_rat hh
  exact G.mul_rat (G.mul_rat hx hy) (hi (G.mul_rat hy hx))

lemma rational_comm_log {x y : VecQ d} :
    ∃ z : VecQ d, realQ z = G.log (G.comm (G.exp (realQ x)) (G.exp (realQ y))) := by
  have ht (v : VecQ d) : rationalPoint (realQ v) := fun i => ⟨v i,rfl⟩
  choose z hz using G.log_rat (G.comm_rat (G.exp_rat (ht x)) (G.exp_rat (ht y)))
  exact ⟨z,funext fun i => (hz i).symm⟩

lemma continuous_comm_log :
    Continuous (Function.uncurry fun x y : Vec d => G.log (G.comm (G.exp x) (G.exp y))) := by
  have hx : Continuous (fun p : Vec d × Vec d => G.exp p.1) := G.smooth_exp.continuous.comp continuous_fst
  have hy : Continuous (fun p : Vec d × Vec d => G.exp p.2) := G.smooth_exp.continuous.comp continuous_snd
  exact G.smooth_log.continuous.comp (G.continuous_mul.comp
    ((G.continuous_mul.comp (hx.prodMk hy)).prodMk
      (G.continuous_inv.comp (G.continuous_mul.comp (hy.prodMk hx)))))

theorem comm_log_mem_centerQ (hK : G.ideal K) (hc : G.CentralizesSecond K)
    {x y : Vec d} (hx : G.log x ∈ realSpace K) (hy : G.log y ∈ realSpace K) :
    G.log (G.comm x y) ∈ realSpace G.centerQ := by
  have he := Promotion.on_realSpace₂ (P := (realSpace G.centerQ : Set (Vec d)))
    (realSpace G.centerQ).closed_of_finiteDimensional G.continuous_comm_log
    (K := K) (W := K)
  suffices h : ∀ a ∈ K, ∀ b ∈ K,
      G.log (G.comm (G.exp (realQ a)) (G.exp (realQ b))) ∈ realSpace G.centerQ by
    simpa only [exp_log] using! he h hx hy
  intro a ha b hb
  obtain ⟨z,hz⟩ := G.rational_comm_log (x := a) (y := b)
  have h1 : G.log (G.exp (realQ a)) ∈ realSpace K := by rw [G.log_exp]; exact realSpace_mem ha
  have h2 : G.log (G.exp (realQ b)) ∈ realSpace K := by rw [G.log_exp]; exact realSpace_mem hb
  have ht := G.central_comm hK hc h1 h2
  rw [← hz]
  apply realSpace_mem
  rw [G.mem_centerQ,hz,G.exp_log]
  exact fun w => Subgroup.mem_center_iff.mp ht (G.ofVec w)

#print axioms central_comm
#print axioms comm_log_mem_centerQ
end Model
end Cyclic.Orders.Nil
end
