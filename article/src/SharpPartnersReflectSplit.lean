import SharpPartnersReflectDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

variable {G : Type}

def tail (u : Three G) : Fin 3 → G := ![u.1,u.2.1,u.2.2]
def fill (i : Fin 4) (t : G) (u : Three G) :=
  i.insertNth (α := fun _ => G) t (tail u)

lemma tail_others (i : Fin 4) (z : Param G) (j : Fin 3) :
    tail (others i z) j = dirs z (i.succAbove j) := by
  fin_cases j <;> rfl

lemma fill_others (i : Fin 4) (z : Param G) :
    fill i (dirs z i) (others i z) = dirs z := by
  funext j
  by_cases he : j=i
  · subst j; rw [fill,Fin.insertNth_apply_same]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
  rw [fill,Fin.insertNth_apply_succAbove,tail_others]

lemma fill_zero [Zero G] (i : Fin 4) (z : Param G) :
    Function.update (fill i 0 (others i z)) i (dirs z i) = dirs z := by
  funext j
  by_cases he : j=i
  · subst j; rw [Function.update_self]
  rw [Function.update_of_ne he]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
  rw [fill,Fin.insertNth_apply_succAbove,tail_others]

lemma split_cube [AddCommGroup G] (F : Family G) (z : Param G) (i : Fin 4) :
    Gowers.cube F (dirs z) z.1 =
      Gowers.face i F (fill i 0 (others i z)) z.1 *
        conj (Gowers.face i (onFace F i) (fill i 0 (others i z)) (z.1+dirs z i)) := by
  have h := Gowers.cube_split F (fill i 0 (others i z)) i z.1 (dirs z i)
  rw [fill_zero] at h
  exact h

variable [MeasurableSpace G]

lemma measurable_tail (j : Fin 3) : Measurable (fun u : Three G => tail u j) := by
  fin_cases j
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

lemma measurable_fill (i : Fin 4) (t : G) (j : Fin 4) :
    Measurable (fun u : Three G => fill i t u j) := by
  by_cases he : j=i
  · subst j; simp only [fill,Fin.insertNth_apply_same]; exact measurable_const
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
  simp only [fill,Fin.insertNth_apply_succAbove]
  exact measurable_tail _

#print axioms split_cube

end Cyclic.Sharp.Reflect
end
