import OrdersCoordLead

/-! Center a periodic curve at any parameter by a bounded left
translation and a single integral right translation. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

def cellRep (G : Model d) (x : Vec d) := (G.fundamental x).choose

def cellLabel (G : Model d) (x : Vec d) := G.mul (G.inv (cellRep G x)) x

lemma cellRep_box (G : Model d) (x : Vec d) : InBox (cellRep G x) :=
  (G.fundamental x).choose_spec.2

lemma cellRep_mem (G : Model d) (x : Vec d) : cellRep G x ∈ Set.Icc (0:Vec d) 1 :=
  ⟨fun i => (cellRep_box G x i).1,fun i => (cellRep_box G x i).2.le⟩

lemma cellLabel_integral (G : Model d) (x : Vec d) : integral (cellLabel G x) :=
  (G.fundamental x).choose_spec.1.symm

lemma cellRep_mul (G : Model d) (x : Vec d) : G.mul (cellRep G x) (cellLabel G x) = x :=
  G.mul_inv_cancel _ _

def center {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (g x) (g y)) : Cycle G p where
  path n := G.mul (G.mul (G.inv (cellRep G (g 0))) (g n)) (G.inv (cellLabel G (g 0)))
  curve := ((G.curve_const _).mul hg).mul (G.curve_const _)
  zero := G.mul_inv (cellLabel G (g 0))
  periodic := by
    intro x y he
    have hi := G.inv_integral (cellLabel_integral G (g 0))
    exact (G.equiv_mul hi _).symm.trans
      (((hp x y he).mul_left (G.inv (cellRep G (g 0)))).trans (G.equiv_mul hi _))

lemma center_recover {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (g x) (g y)) (n : ℤ) :
    G.mul (G.mul (cellRep G (g 0)) ((center hg hp).path n)) (cellLabel G (g 0)) = g n := by
  simp only [center,← G.assoc,G.mul_inv]
  simp

lemma center_project {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (g x) (g y)) (n : ℤ) :
    G.project (G.mul (cellRep G (g 0)) ((center hg hp).path n)) = G.project (g n) :=
  G.project_eq.mpr (Model.equiv_iff.mpr ⟨_,cellLabel_integral G _,center_recover hg hp n⟩)

namespace Cycle
variable (g : Cycle G p)

def x (h : ℤ) := cellRep G (g.path h)
def gamma (h : ℤ) := cellLabel G (g.path h)

lemma x_box (h : ℤ) : InBox (g.x h) := cellRep_box _ _
lemma x_mem (h : ℤ) : g.x h ∈ Set.Icc (0:Vec d) 1 := cellRep_mem _ _
lemma gamma_integral (h : ℤ) : integral (g.gamma h) := cellLabel_integral _ _
lemma x_mul_gamma (h : ℤ) : G.mul (g.x h) (g.gamma h) = g.path h := cellRep_mul _ _

lemma shift_periodic (h : ℤ) (n m : ℤ) (he : (n:ZMod p) = (m:ZMod p)) :
    G.EquivMod (g.path (n+h)) (g.path (m+h)) :=
  g.periodic _ _ (by rw [Int.cast_add,Int.cast_add,he])

def shift (h : ℤ) : Cycle G p := center (curve_shift g.curve h) (g.shift_periodic h)

lemma shift_path (h n : ℤ) : (g.shift h).path n =
    G.mul (G.mul (G.inv (g.x h)) (g.path (n+h))) (G.inv (g.gamma h)) := by
  simp only [shift,center,zero_add,x,gamma]

lemma shift_recover (h n : ℤ) :
    G.mul (G.mul (g.x h) ((g.shift h).path n)) (g.gamma h) = g.path (n+h) := by
  simpa only [zero_add] using! center_recover (curve_shift g.curve h) (g.shift_periodic h) n

theorem shift_project (h n : ℤ) :
    G.project (G.mul (g.x h) ((g.shift h).path n)) = G.project (g.path (n+h)) :=
  G.project_eq.mpr (Model.equiv_iff.mpr ⟨_,g.gamma_integral h,g.shift_recover h n⟩)

#print axioms shift_recover
#print axioms shift_project
end Cycle

def Lower (G : Model d) (g : ℤ → Vec d) : Prop :=
  ∀ i, curveGrading.deg (G.w i - 1) (fun n => g n i)

lemma lower_const (G : Model d) (x : Vec d) : Lower G (fun _ => x) :=
  fun i => curveGrading.const (x i)

lemma cross_lower {k : ℕ} {f : Vec d → Vec d → ℝ} {g h : ℤ → Vec d}
    (hf : Cross G.w k f) (hg : G.Curve g) (hh : G.Curve h) (hl : Lower G g ∨ Lower G h) :
    curveGrading.deg (k-1) (fun n => f (g n) (h n)) := by
  induction hf with
  | zero => exact curveGrading.const 0
  | pair i j =>
    rcases hl with h'|h'
    · exact curveGrading.mono (by have := G.positive i; omega :
        (G.w i-1)+G.w j ≤ G.w i+G.w j-1) (curveGrading.mul (h' i) (hh j))
    exact curveGrading.mono (by have := G.positive j; omega :
      G.w i+(G.w j-1) ≤ G.w i+G.w j-1) (curveGrading.mul (hg i) (h' j))
  | @left k f i hf ih =>
    by_cases hk : k = 0
    · have hz (n : ℤ) : f (g n) (h n) = 0 :=
        G.cross_vanish hf (G.level_one _) (G.level_one _) (by omega)
      simp only [hz,mul_zero]
      exact curveGrading.const 0
    exact curveGrading.mono (by omega : G.w i+(k-1) ≤ G.w i+k-1)
      (curveGrading.mul (hg i) ih)
  | @right k f i hf ih =>
    by_cases hk : k = 0
    · have hz (n : ℤ) : f (g n) (h n) = 0 :=
        G.cross_vanish hf (G.level_one _) (G.level_one _) (by omega)
      simp only [hz,mul_zero]
      exact curveGrading.const 0
    exact curveGrading.mono (by omega : G.w i+(k-1) ≤ G.w i+k-1)
      (curveGrading.mul (hh i) ih)
  | scale q _ ih => exact curveGrading.scale _ ih
  | add _ _ ih ig => exact curveGrading.add ih ig
  | mono h _ ih => exact curveGrading.mono (Nat.sub_le_sub_right h 1) ih

lemma lead_lower {g h : ℤ → Vec d} {k : ℕ} {i : Fin d} (hk : 1 ≤ k)
    (hlo : curveGrading.deg (k-1) (fun n => g n i - h n i)) :
    lead k g i = lead k h i := by
  rw [lead_apply,lead_apply,← sub_eq_zero,← sLead_sub]
  exact sLead_zero_of_lt hlo (by omega)

lemma lead_const_mul {g : ℤ → Vec d} (hg : G.Curve g) (x : Vec d) (i : Fin d) :
    lead (G.w i) (fun n => G.mul x (g n)) i = lead (G.w i) g i := by
  apply lead_lower (G.positive i)
  have h := cross_lower (G.law i) (G.curve_const x) hg (.inl (lower_const G x))
  convert curveGrading.add h (curveGrading.const (x i)) using 1
  funext n
  ring

lemma lead_mul_const {g : ℤ → Vec d} (hg : G.Curve g) (x : Vec d) (i : Fin d) :
    lead (G.w i) (fun n => G.mul (g n) x) i = lead (G.w i) g i := by
  apply lead_lower (G.positive i)
  have h := cross_lower (G.law i) hg (G.curve_const x) (.inr (lower_const G x))
  convert curveGrading.add h (curveGrading.const (x i)) using 1
  funext n
  ring

lemma center_lead {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x:ZMod p) = (y:ZMod p) → G.EquivMod (g x) (g y))
    (k : ℕ) (i : Fin d) (hi : G.w i = k) :
    lead k (center hg hp).path i = lead k g i := by
  subst k
  exact (lead_mul_const ((G.curve_const _).mul hg) _ i).trans (lead_const_mul hg _ i)

theorem normalize {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x:ZMod p) = (y:ZMod p) → G.EquivMod (g x) (g y)) :
    ∃ x ∈ Set.Icc (0:Vec d) 1, ∃ f : Cycle G p,
      (∀ n, G.project (G.mul x (f.path n)) = G.project (g n)) ∧
      ∀ k i, G.w i = k → lead k f.path i = lead k g i :=
  ⟨_,cellRep_mem G (g 0),center hg hp,center_project hg hp,center_lead hg hp⟩

lemma Cycle.shift_lead (g : Cycle G p) (h : ℤ) (k : ℕ) (i : Fin d) (hi : G.w i = k) :
    lead k (g.shift h).path i = lead k g.path i := by
  refine (center_lead (curve_shift g.curve h) (g.shift_periodic h) k i hi).trans ?_
  simpa only [mul_one,Int.cast_one,one_pow,one_mul,add_comm h]
    using lead_affine g.curve h 1 k i hi

namespace Cycle
variable (g : Cycle G p)

lemma first_split (h : ℤ) (i : Fin d) (hi : G.w i = 1) :
    g.x h i + g.gamma h i = (h:ℝ)*g.path 1 i := by
  rw [← G.mul_low (G.level_one (g.x h)) (G.level_one (g.gamma h)) i (by omega),
    g.x_mul_gamma,g.first _ _ hi]

theorem gamma_first (h : ℤ) (i : Fin d) (hi : G.w i = 1) :
    g.gamma h i = (⌊(h:ℝ)*g.path 1 i⌋:ℝ) := by
  obtain ⟨z,hz⟩ := g.gamma_integral h i
  have hx : ⌊g.x h i⌋ = 0 := Int.floor_eq_zero_iff.mpr (g.x_box h i)
  rw [← g.first_split h i hi,hz,Int.floor_add_intCast,hx,zero_add]

theorem x_first (h : ℤ) (i : Fin d) (hi : G.w i = 1) :
    g.x h i = Int.fract ((h:ℝ)*g.path 1 i) := by
  rw [Int.fract,← g.gamma_first h i hi,← g.first_split h i hi,add_sub_cancel_right]

theorem shift_agree (h n : ℤ) : G.Agree 2 (g.path n) ((g.shift h).path n) := by
  intro i hi
  have hw : G.w i = 1 := by have := G.positive i; omega
  have he := g.shift_lead h 1 i hw
  simp only [lead,zero_add,g.zero,(g.shift h).zero,sub_zero] at he
  rw [g.first _ i hw,(g.shift h).first _ i hw,he]

theorem shift_lower (h : ℤ) : Lower G (fun n => (g.shift h).path n - g.path n) := by
  intro i
  have hp : G.w i - 1 + 1 = G.w i := Nat.sub_add_cancel (G.positive i)
  apply deg_of_sLead_zero
  · rw [hp]
    exact curveGrading.sub ((g.shift h).curve i) (g.curve i)
  rw [hp,← lead_apply,lead_sub,Pi.sub_apply,g.shift_lead h _ i rfl,sub_self]

end Cycle
#print axioms normalize
#print axioms Cycle.x_first
#print axioms Cycle.gamma_first
#print axioms Cycle.shift_agree
#print axioms Cycle.shift_lower
end Cyclic.Orders.Nil.Balance
