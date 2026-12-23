import OrdersControlBasisAdapted

/-!
# The new coordinate and its leading term

Strictly lower degree of the correction makes the coordinate a test
in the new model. An integral leading coefficient can be canceled by
a lattice-valued curve along that axis on the right.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Vertical (pairing)
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {L : Test G}
def ReducedLaw (G : Model d) (i : Fin d) :=
  Cross G.w (G.w i - 1) (fun x y => G.mul x y i - (x i + y i))

lemma axis_pair (i : Fin d) (x : Vec d) : pairing (Pi.single i 1) x = x i := by
  simp [pairing,Pi.single_apply]

namespace ReducedLaw
variable {i : Fin d} (h : ReducedLaw G i)

include h in
lemma comm_zero (a b : Fin d) (he : G.w a + G.w b = G.w i) :
    G.comm (axis a 1) (axis b 1) i = 0 := by
  have ha := G.axis_level a 1
  have hb := G.axis_level b 1
  have hp := G.positive i
  have hx := G.cross_vanish h ha hb (by omega)
  have hy := G.cross_vanish h hb ha (by omega)
  have hc := G.mul_low (G.level_comm ha hb) (G.level_one (G.mul (axis b 1) (axis a 1))) i (by omega)
  have hk (x y : Vec d) : G.mul (G.comm x y) (G.mul y x) = G.mul x y :=
    G.inv_mul_cancel_right _ _
  rw [hk] at hc
  linarith

def test (h : ReducedLaw G i) : Test G where
  k := G.w i
  pos := G.positive i
  le := G.degree i
  l := Pi.single i 1
  ne := fun he => by simpa using congrFun he i
  support j he := Pi.single_eq_of_ne (ne_of_apply_ne G.w he) _
  kills a b he := (axis_pair _ _).trans (h.comm_zero a b he)

end ReducedLaw

lemma Cycle.residual (g : Cycle G p) (i : Fin d)
    (hm : ∃ m : ℤ, lead (G.w i) g.path i = m) :
    ∃ b : ℤ → ℝ, curveGrading.deg (G.w i - 1) b ∧ b 0 = 0 ∧
      ∀ n, ∃ z : ℤ, b n - g.path n i = z := by
  obtain ⟨m,hm⟩ := hm
  let b := fun n : ℤ => g.path n i - m * Period.bin (G.w i) n
  have hk := G.positive i
  have hs : G.w i - 1 + 1 = G.w i := Nat.sub_add_cancel hk
  have hb : curveGrading.deg (G.w i) b :=
    curveGrading.sub (g.curve i) (curveGrading.scale _ (Period.bin_deg curveGrading curve_id _))
  have hz : sLead (G.w i) b = 0 := by
    rw [lead_apply] at hm
    unfold b
    rw [sLead_sub,sLead_mul,sLead_bin,if_pos rfl,mul_one,hm,sub_self]
  refine ⟨b,deg_of_sLead_zero (by rwa [hs]) (by rwa [hs]),?_,?_⟩
  · have he : Period.bin (G.w i) 0 = 0 := by
      simpa only [hs] using Period.bin_at_zero (G.w i-1)
    simp [b,g.zero,he]
  intro n
  obtain ⟨a,ha⟩ := Period.bin_int (G.w i) n
  exact ⟨-(m*a),by simp only [b,ha,Int.cast_neg,Int.cast_mul];ring⟩

theorem Cycle.correct (g : Cycle G p) (i : Fin d)
    (hm : ∃ m : ℤ, lead (G.w i) g.path i = m) :
    ∃ g' : Cycle G p, (∀ n, G.EquivMod (g.path n) (g'.path n)) ∧
      curveGrading.deg (G.w i - 1) (fun n => g'.path n i) := by
  obtain ⟨b,hb,hz,he⟩ := g.residual i hm
  let a := fun n => axis i (b n - g.path n i)
  have ha : G.Curve a := by
    intro j
    change curveGrading.deg (G.w j) (fun n => a n j)
    by_cases hj : j = i
    · subst j
      simp only [a,axis_self]
      exact curveGrading.sub (curveGrading.mono (Nat.sub_le _ _) hb) (g.curve i)
    simp only [a,axis,if_neg hj]
    exact curveGrading.const _
  have hv (n) : G.EquivMod (g.path n) (G.mul (g.path n) (a n)) := by
    obtain ⟨z,ht⟩ := he n
    exact G.equiv_mul (by unfold a; rw [ht];exact axis_int _ _) _
  have h0 : G.mul (g.path 0) (a 0) = 0 := by
    simp only [g.zero,G.zero_mul,a,hz,Pi.zero_apply,sub_zero]
    funext j;simp [axis]
  let g' : Cycle G p :=
    ⟨_,g.curve.mul ha,h0,fun x y hxy => (hv x).symm.trans ((g.periodic x y hxy).trans (hv y))⟩
  have heq : (fun n => g'.path n i) = b := by
    funext n
    change G.mul _ (axis i _) i = _
    rw [G.mul_low (G.level_one _) (G.axis_level _ _) _ (by omega),axis_self,add_sub_cancel]
  exact ⟨g',hv,heq.symm ▸ hb⟩

#print axioms Cycle.correct
end Cyclic.Orders.Nil.Balance
