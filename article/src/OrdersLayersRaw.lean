import OrdersFibreDilate
import OrdersMomentsBudget
import OrdersMomentsRecover

/-! Positive-base differences as a symmetric array. The defect in
one slot is precisely one more difference at the original base. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Coarse
open Finset Moments
open scoped Classical
set_option autoImplicit false
variable {m : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def raw (f : H → V) (s : Fin m → H) := alt (fun w => f (slot w (s,0)))

theorem alt_cons (f : H → V) (s : Fin m → H) (x a : H) :
    alt (fun w => f (slot w (Fin.cons a s,x))) =
      alt (fun w => f (slot w (s,x))) - alt (fun w => f (slot w (s,x+a))) := by
  have he : (univ : Word (m+1)) = insert 0 (univ.map (Fin.succEmb m)) := by
    rw [Fin.univ_succ,cons_eq_insert]; rfl
  have hh (y : H) : diff (univ.map (Fin.succEmb m)) f (Fin.cons a s,y) =
      alt (fun w => f (slot w (s,y))) := by
    rw [diff,signed_map,← signed_full]
    apply signed_congr
    intro w _
    exact congrArg f (Gowers.vertex_cons _ _ _ _)
  rw [← signed_full,← diff,he,diff_insert (Gowers.zero_notMem_succ _),hh]
  simp only [Fin.cons_zero,hh]

theorem raw_symm (f : H → V) : Moments.symm (raw (m := m) f) := by
  intro s r hr
  let e := Equiv.ofBijective r hr
  unfold raw alt
  refine Fintype.sum_equiv e.finsetCongr _ _ ?_
  intro w
  simp only [Equiv.finsetCongr_apply,card_map,slot_eq,sum_map,Function.comp_apply]
  rfl

theorem raw_defect (f : H → V) (i : Fin m) (s : Fin m → H) (a b : H) :
    Cube.defect (line (raw f) i s) a b = raw f (Fin.cons a (Function.update s i b)) := by
  have h := diff_split univ f i (Function.update s i a,0) b
  have hg : grow i (Function.update s i a,0) b = (Function.update s i (a+b),0) := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases he : j = i
    · simp [he,grow,pin]
    simp [grow,pin,he]
  have ht : tail i (Function.update s i a,0) b = (Function.update s i b,a) := by
    simp [tail]
  rw [Split,hg,ht,if_pos (mem_univ i)] at h
  simp only [diff,signed_full] at h
  rw [Cube.defect,line,line,line,raw,raw,raw,raw,alt_cons,zero_add,h]
  abel

theorem raw_vanish (f : H → V) : Moments.vanishes (raw (m := m) f) := by
  intro s i hi
  have h := diff_split univ f i (s,0) 0
  have hg : grow i (s,0) 0 = (s,0) := by
    have hz : pin i (0 : H) = 0 := by ext; simp [pin]
    simp [grow,hz]
  have ht : tail i (s,0) 0 = (s,0) := by
    have he : Function.update s i 0 = s := hi ▸ Function.update_eq_self _ _
    simp [tail,he,hi]
  rw [Split,hg,ht,if_pos (mem_univ i)] at h
  rw [raw,← signed_full]
  exact (add_eq_left.mp h.symm)

#print axioms raw_vanish
#print axioms raw_symm
#print axioms raw_defect
#print axioms alt_cons
end Cyclic.Orders.Agreement.Coarse
end
