import OrdersCoefficientsNearFourSlope

/-! Convert the corrected graph to a single joint regular lift, then
undo each input scale only once. The bound on the scales is one-sided. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

lemma enlarge {p l n m : ℕ} {Z : ZMod p → Vec l} (h : Lifts n Z) (hn : n ≤ m) :
    Lifts m Z :=
  ⟨h.size.trans hn,fun x i => (h.bound x i).trans (pow_le_pow_right₀ (by norm_num) hn),
    h.character,@fun _ => (h.regular : (Cube.values (defect Z)).card ≤ 2^n).trans
      (Nat.pow_le_pow_right (by decide) hn)⟩

theorem of_snap (hs : Snap) (hT : TorsionLifts) : Slope.MetricLift := by
  intro A hA
  obtain ⟨c,hc,hc'⟩ := hs (A+A) (by omega)
  obtain ⟨b,hb,hb'⟩ := hT c hc
  let C := A+(b+c)
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := hc' n hn
  refine ⟨R,?_⟩
  intro p _ hp r m hr hm U W _ M hM S F h
  let bnd := fun i => (2:ℝ)^(A*n)/(M i:ℝ)
  have hbnd (i) : 0 < bnd i := div_pos (by positivity) (Nat.cast_pos.mpr (hM i))
  let π := QuotientAddGroup.mk' (fibre W m)
  let L := pushMod U W bnd
  have hg : eps ((A+A)*n) ≤ Cube.pr (Good L S (π ∘ F)) := by
    apply (eps_le (Nat.mul_le_mul_right n (Nat.le_add_right A A))).trans (h.trans ?_)
    apply Cube.pr_mono
    intro q hq
    refine ⟨hq.1,?_⟩
    have he : Slope.alt4 (π ∘ F) q = π (Slope.alt4 F q) := by
      simp only [Slope.alt4,Function.comp_apply,map_add,map_sub]
    rw [he]
    exact (close_iff hbnd zero_le_one U W _).mpr (fun i => by rw [mul_one]; exact hq.2 i)
  have hd : m*r ≤ 2^((A+A)*n) := by rw [add_mul,pow_add]; exact Nat.mul_le_mul hm hr
  obtain ⟨S',g,hS',hQ,hfit⟩ := hR hp hd L S _ hg
  obtain ⟨T,ht,hpr,l,D,Z,V,v,hD,hd',hZ,hg'⟩ :=
    hb' n hn π (QuotientAddGroup.mk'_surjective _) S' g hQ
  have hC : b*n ≤ C*n := Nat.mul_le_mul_right _ (by unfold C; omega)
  refine ⟨T,fun x hx => hS' _ (ht x hx),(eps_le hC).trans hpr,D,hD,
    hd'.trans (Nat.pow_le_pow_right (by decide) hC),l,Z,enlarge hZ hC,v,V,?_⟩
  intro x hx i
  have hh := (hfit x (ht _ hx)).nsmul D
  rw [Function.comp_apply,nsmul_sub,hg' x hx,← map_nsmul,← map_sub] at hh
  have h' := (close_iff hbnd (by positivity) U W _).mp hh i
  obtain ⟨y,hy,hy',hw⟩ := h'
  refine ⟨y,hy.trans ?_,hy',hw⟩
  have hd'' : (D:ℝ) ≤ 2^(b*n) := by exact_mod_cast hd'
  have he : (2:ℝ)^(C*n)/M i = bnd i * (2^(b*n)*2^(c*n)) := by
    unfold bnd C
    rw [add_mul,add_mul,pow_add,pow_add]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd'' (by positivity)) (hbnd i).le

#print axioms of_snap
end Cyclic.Orders.NearFour.Metric
end
