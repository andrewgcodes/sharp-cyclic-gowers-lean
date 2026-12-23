import OrdersNetworkPairSpace
import OrdersNetworkTorusFibre

/-! The first-layer torus and the image of the paired quotient. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

abbrev A := Hor G → UnitAddCircle
abbrev law : Measure (A G) := CircleLaw (Hor G)
def horizontal (x : Vec d) (j : Hor G) := x j.val

def horLift (v : Hor G → ℝ) (i : Fin d) : ℝ :=
  if h : G.w i = 1 then v ⟨i,h⟩ else 0

def shift (t : A G) := horLift G (circleRep t)

lemma horizontal_mul (x y : Vec d) :
    horizontal G (G.mul x y) = horizontal G x + horizontal G y := by
  funext i
  exact G.mul_low (G.level_one x) (G.level_one y) _ (by rw [i.property];decide)

lemma horizontal_inv (x : Vec d) : horizontal G (G.inv x) = -horizontal G x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← horizontal_mul,G.inv_mul]
  rfl

lemma horizontal_agree {x y : Vec d} : horizontal G x = horizontal G y ↔ G.Agree 2 x y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,by have := G.positive i;omega⟩
  intro h
  exact funext fun i => h _ (by rw [i.property];decide)

lemma horizontal_level {x : Vec d} : horizontal G x = 0 ↔ G.level 2 x :=
  horizontal_agree G (y := 0)

@[simp] lemma horizontal_lift (v : Hor G → ℝ) : horizontal G (horLift G v) = v := by
  funext i
  simp [horizontal,horLift,i.property]

lemma horLift_continuous : Continuous (horLift G) := by
  apply continuous_pi
  intro i
  by_cases hi : G.w i = 1
  · simp only [horLift,dif_pos hi];exact continuous_apply _
  simp only [horLift,dif_neg hi];exact continuous_const

lemma horLift_integral (x : Hor G → ℝ) (hx : ∀ i, ∃ n : ℤ, x i = (n:ℝ)) :
    integral (horLift G x) := by
  intro i
  by_cases hi : G.w i = 1
  · simp only [horLift,dif_pos hi];exact hx _
  exact ⟨0,by simp [horLift,hi]⟩

lemma shift_measurable : Measurable (shift G) :=
  (horLift_continuous G).measurable.comp circleRep_meas

lemma red_mul (x y : Vec d) : TorusKernel.red (horizontal G) (G.mul x y) =
    TorusKernel.red (horizontal G) x + TorusKernel.red (horizontal G) y := by
  unfold TorusKernel.red
  rw [horizontal_mul]
  exact funext fun _ => AddCircle.coe_add _ _ _

lemma red_lattice {x : Vec d} (hx : integral x) : TorusKernel.red (horizontal G) x = 0 := by
  funext i
  obtain ⟨n,hn⟩ := hx i.val
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp [horizontal,hn]⟩

def base (x : G.Space) : A G := TorusKernel.red (horizontal G) (G.rep x)

@[simp] lemma base_project (x : Vec d) :
    base G (G.project x) = TorusKernel.red (horizontal G) x := by
  obtain ⟨a,ha,he⟩ := Model.equiv_iff.mp (G.project_eq.mp (G.project_rep (G.project x)))
  conv_rhs => rw [← he,red_mul,red_lattice G ha,add_zero]
  rfl

lemma base_action (g : Vec d) (x : G.Space) :
    base G (G.leftAction g x) = TorusKernel.red (horizontal G) g + base G x := by
  obtain ⟨y,rfl⟩ := G.project_surjective x
  rw [Model.leftAction_project,base_project,base_project,red_mul]

lemma base_shift (t : A G) : TorusKernel.red (horizontal G) (shift G t) = t := by
  unfold TorusKernel.red shift
  rw [horizontal_lift]
  exact funext fun _ => AddCircle.coe_equivIco

lemma base_continuous : Continuous (base G) := by
  apply (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr
  change Continuous (fun x : Vec d => base G (G.project x))
  simp_rw [base_project]
  exact continuous_pi fun i => (AddCircle.continuous_mk' _).comp (continuous_apply i.val)

theorem joint_range :
    Set.range (joint G) = {z | base G z.1 = base G z.2} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := (H G).project_surjective x
    have h := (horizontal_agree G).mpr (same G x)
    simp only [joint,fst_project,snd_project,Set.mem_ofPred_eq,base_project]
    unfold TorusKernel.red
    rw [h]
  rcases z with ⟨x,y⟩
  obtain ⟨x,rfl⟩ := G.project_surjective x
  obtain ⟨y,rfl⟩ := G.project_surjective y
  intro h
  change base G (G.project x) = base G (G.project y) at h
  rw [base_project,base_project] at h
  let z := horizontal G x - horizontal G y
  have hz : integral (horLift G z) := by
    apply horLift_integral
    intro i
    have hi : (↑(z i) : UnitAddCircle) = 0 := by
      rw [show z i = horizontal G x i - horizontal G y i from rfl,
        AddCircle.coe_sub,sub_eq_zero]
      exact congrFun h i
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hi
    exact ⟨n,by simpa using hn.symm⟩
  have ha : G.Agree 2 x (G.mul y (horLift G z)) := by
    rw [← horizontal_agree,horizontal_mul,horizontal_lift]
    exact (add_sub_cancel _ _).symm
  refine ⟨(H G).project (pack G x (G.mul y (horLift G z))),?_⟩
  rw [joint,fst_project,snd_project,pack_left,pack_right G ha,G.project_eq.mpr (G.equiv_mul hz y).symm]

#print axioms joint_range
#print axioms base_continuous
end Cyclic.Orders.Nil.Pair
end
