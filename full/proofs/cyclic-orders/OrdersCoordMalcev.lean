import OrdersCoordMalcevBasic

/-! At any positive weight the ordered factors commute modulo the
next layer. The adapted chart detects that kernel coordinatewise. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open Multiplicative (ofAdd)
open scoped commutatorElement
set_option autoImplicit false
variable {d : ℕ} {H K : Type} [Group H] [Group K] (P : Frame d H)

theorem layer_normal (n : ℕ) : (P.layer n).Normal where
  conj_mem x hx g := by
    have hg : g ∈ P.layer 0 := by
      obtain ⟨y,rfl⟩ := P.chart.surjective g
      exact (P.adapted _ _).mpr fun i hi => by omega
    have hc := P.comm hg hx
    rw [Nat.zero_add,commutatorElement_def] at hc
    simpa only [inv_mul_cancel_right] using (P.layer n).mul_mem hc hx

private lemma layer_collect {n : ℕ} (hn : 1 ≤ n)
    (φ : H →* K) (hφ : ∀ g ∈ P.layer (n+1), φ g = 1)
    {u v : Vec d} (hu : ∀ i, P.w i < n → u i = 0) (hv : ∀ i, P.w i < n → v i = 0) :
    φ (P.chart u) * φ (P.chart v) = φ (P.chart (u+v)) := by
  apply P.chart_mul_of_commute
  intro i j _
  by_cases hi : P.w i < n
  · rw [hu i hi,P.axis_zero,map_one]
    exact Commute.one_left _
  by_cases hj : P.w j < n
  · rw [hv j hj,P.axis_zero,map_one]
    exact Commute.one_right _
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact hφ _ (P.decreasing (show n+1 ≤ P.w i+P.w j by omega)
    (P.comm (P.axis_mem _ _) (P.axis_mem _ _)))

theorem layer_add (i : Fin d) {x y : H} (hx : x ∈ P.layer (P.w i))
    (hy : y ∈ P.layer (P.w i)) :
    P.chart.symm (x*y) i = P.chart.symm x i + P.chart.symm y i := by
  let n := P.w i
  have : (P.layer (n+1)).Normal := P.layer_normal (n+1)
  let φ := QuotientGroup.mk' (P.layer (n+1))
  have hφ (g : H) : φ g = 1 ↔ g ∈ P.layer (n+1) := QuotientGroup.eq_one_iff g
  have hc {u v : Vec d} :=
    P.layer_collect (n := n) (u := u) (v := v) (P.positive i) φ (fun g => (hφ g).mpr)
  let u := P.chart.symm x
  let v := P.chart.symm y
  let w := P.chart.symm (x*y)
  have he (z : H) (hz : z ∈ P.layer n) : ∀ l, P.w l < n → P.chart.symm z l = 0 :=
    (P.adapted _ n).mp (by rwa [Equiv.apply_symm_apply])
  have hu := he x hx
  have hv := he y hy
  have hw := he (x*y) ((P.layer n).mul_mem hx hy)
  have huv : ∀ l, P.w l < n → (u+v) l = 0 := fun l hl => by
    rw [Pi.add_apply,show u l = 0 from hu l hl,show v l = 0 from hv l hl,zero_add]
  have hw' : ∀ l, P.w l < n → (-w) l = 0 := fun l hl => by
    rw [Pi.neg_apply,show w l = 0 from hw l hl,neg_zero]
  have hatt : φ (P.chart (u+v)) = φ (P.chart w) := by
    rw [← hc hu hv]
    simp [w]
  have hker : P.chart (u+v + -w) ∈ P.layer (n+1) := by
    rw [← hφ,← hc huv hw',hatt,hc hw hw',add_neg_cancel,P.zero,map_one]
  have h := (P.adapted _ _).mp hker i (Nat.lt_succ_self n)
  rw [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,sub_eq_zero] at h
  exact h.symm

#print axioms layer_normal
#print axioms layer_add
end Cyclic.Orders.Nil.Malcev.Frame
