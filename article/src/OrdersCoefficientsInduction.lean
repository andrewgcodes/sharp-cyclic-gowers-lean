import OrdersCoefficientsCapture
import OrdersCoefficientsUpgrade

/-! Simultaneous all-order induction. The list and alphabet appear only
in the height budget, never in the density exponent. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact
open Return (Steps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k n m c : ℕ}

theorem height_zero : RationalHeight 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n m d t hn hm hd H V _ _ _ _ B _ A q P _ h
  let S := fun x => A x ∧ Thick B t (RBox m P) (q x)
  refine ⟨S,d,P,fun _ hx => hx.1,?_,by simpa using hd,fun i => Or.inr ⟨i,rfl⟩,?_⟩
  · rw [one_mul,← show pr (fun z : Params 0 H => S z.2) = pr S by
      rw [Cube.pr_pair (fun (_ : Steps 0 H) x => S x),Law.avg_const]]
    apply h.trans (Cube.pr_mono ?_)
    rintro ⟨u,x⟩ ⟨ha,hq⟩
    refine ⟨by simpa [slot,Gowers.vertex] using ha ∅,?_⟩
    have hz : (univ : Finset (Word 0)) = {∅} :=
      Finset.ext fun w => by rw [mem_singleton]; exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
    rw [alt,hz,sum_singleton,card_empty,pow_zero,one_smul] at hq
    simpa [slot,Gowers.vertex] using hq
  · intro x hx
    rw [pow_one]
    exact hx.2.mono (Nat.le_mul_of_pos_left _ (by omega)) (fun _ h => h)

theorem capture_zero : Capture 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n m d t hn hm hd H V _ _ _ _ B _ S f P _ h _
  obtain ⟨x,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le h)
  refine ⟨S,1,fun _ => f x,fun _ h => h,by simpa using h,by rw [pow_one]; omega,
    fun _ => Or.inl ⟨x,hx,rfl⟩,?_⟩
  intro y _
  have hey : y = x := Subsingleton.elim _ _
  subst y
  exact ⟨f x,(IBox.one _ _).rational,by rw [sub_self]; exact B.zero _⟩

namespace Lowering

def width (k c m : ℕ) := ((m+1)*4 + m*2^k)^c
def size (k c m : ℕ) :=
  (c*2+2)*m + (m+width k c m*2^k) + (m+width k c m+1)
def budget (k c j m : ℕ) := size k c m ^ j * (1+width k c m*4)

lemma growth (k c j : ℕ) : Growth (budget k c j) := by
  have u := Growth.base
  have h := Growth.const 1
  have w : Growth (width k c) :=
    (((u.add h).mul (Growth.const 4)).add (u.mul (Growth.const (2^k)))).pow c
  have a : Growth (size k c) := (((Growth.const (c*2+2)).mul u).add
    (u.add (w.mul (Growth.const (2^k))))).add ((u.add w).add h)
  exact (a.pow j).mul (h.add (w.mul (Growth.const 4)))

end Lowering

theorem height_step (hl : Capture k) (hk : RationalHeight k) : RationalHeight (k+1) := by
  obtain ⟨a,ha,h⟩ := hk
  obtain ⟨c,hc,hc'⟩ := hl
  obtain ⟨e,he⟩ := Lowering.growth k c a
  let C := a*(c*2+2)+e+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n m d t hn hm hd H V _ _ _ _ B hB A q P hsym hq
  obtain ⟨r,W,hr,hw,hE⟩ := lower_faces hn hm hd hB hc' hsym hq
  let w := Lowering.width k c m
  let u := Lowering.size k c m
  change r ≤ m+w*2^k at hr
  have hs : (c*2+2)*n ≤ u := by
    have hv := Nat.mul_le_mul_left (c*2+2) hm
    unfold u Lowering.size
    omega
  have hs' : m+w+1 ≤ u := Nat.le_add_left _ _
  have hr' : r ≤ u := by
    apply hr.trans
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have he' : eps ((c*2+2)*n) ≤ pr (event (k := k) A q
      (Thick B ((1+w*4)*t) (RBox u W))) :=
    hE.trans (Cube.pr_mono (event_mono (fun _ h => h)
      (fun _ h => h.mono le_rfl (fun _ hy => hy.mono hs'))))
  have hsy := hsym.trans (Nat.pow_le_pow_right (by decide) (show m ≤ u by omega))
  obtain ⟨S,j,Q,hS,hpr,hj,hQ,hfit⟩ := h (by nlinarith) hs hr' B hB A q W hsy he'
  have hb : u^a * (1+w*4) ≤ m^C :=
    (he m (by omega)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  have hb' : u^a ≤ m^C := (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+w*4)).trans hb
  refine ⟨S,j,Q,hS,?_,hj.trans hb',fun i => source_trans hw (hQ i),?_⟩
  · rw [← mul_assoc] at hpr
    exact (eps_le (Nat.mul_le_mul_right _ (by unfold C; omega))).trans hpr
  intro x hx
  apply (hfit x hx).mono _ (fun _ hy => hy.mono hb')
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hb

theorem height_of_capture (h : ∀ j, j < k → Capture j) : RationalHeight k := by
  induction k with
  | zero => exact height_zero
  | succ k ih => exact height_step (h k (by omega)) (ih fun j hj => h j (by omega))

theorem integral_of_capture (h : ∀ j, j ≤ k → Capture j) : IntegralHeight (k+1) :=
  integral_of_rational (height_of_capture fun j hj => h j (by omega))

theorem height_one : RationalHeight 1 := height_step capture_zero height_zero
theorem integral_one : IntegralHeight 1 := integral_of_rational height_one

#print axioms height_step
#print axioms integral_of_capture
#print axioms integral_one
end Cyclic.Orders.Coefficients
end
