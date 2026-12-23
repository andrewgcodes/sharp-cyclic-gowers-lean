import OrdersMomentsPolar

/-! Homogenization. At the origin every surviving assignment of the e
increments is a permutation. Moving the base costs one more difference. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Propagate
namespace Reduce

variable {e L M : ℕ} {H : Type} [AddCommGroup H] {F D : Finset (H → ℝ)}
def diag (e : ℕ) (f : H → ℝ) (x : H) := pol f (fun _ : Fin e => x)

def coeff (e : ℕ) : ℤ := (-1:ℤ)^e * e.factorial

lemma coeff_ne (e : ℕ) : coeff e ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.factorial_pos e).ne')

lemma diag_origin (Q : Moments.Budget ℝ) {f : H → ℝ} {h : Fin e → H}
    (hb : Moments.localDefects Q h (pol f)) :
    Q.holds (2^e * Moments.expansionCost e)
      (delta (diag e f) h 0 - coeff e • pol f h) := by
  let x := fun _ : Fin e => ()
  let F := fun u => ∑ r, pol f (Moments.term x x h r u)
  have he (t : Word e) : Moments.inputs x h t ∘ x = fun _ : Fin e => slot t (h,(0:H)) := by
    ext j
    simp [Moments.inputs,x,Moments.slot_eq,sum_ite_mem]
  have hm : Moments.multiplicity x () = e := by
    simp [Moments.multiplicity,Moments.Fibre,Fintype.card_subtype,x]
  have hres : Moments.signed univ F = coeff e • pol f h := by
    have hx := Moments.expanded_test (D := Unit) (fun _ => x)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => pol f)
      (fun _ => pol_zero f) (fun _ => pol_symm f) () h
    simp only [Fintype.sum_unique,Fintype.prod_unique,hm] at hx
    exact hx.trans (by rw [coeff,mul_smul,smul_comm,natCast_zsmul])
  have hs (t : Word e) : Q.holds (Moments.expansionCost e)
      (diag e f (slot t (h,0)) - F t) := by
    have ha := Q.expand (pol_zero f) hb x x t
    rw [he] at ha
    exact ha
  have hd := Q.alt _ hs
  rw [Moments.signed_sub,hres,Moments.signed_full] at hd
  exact hd

lemma delta_linear {X : Type} [AddCommGroup X] (f : H → ℝ) (φ : X →+ H)
    (t : Fin e → X) (x : X) :
    delta (f ∘ φ) t x = delta f (φ ∘ t) (φ x) := by
  simp only [Propagate.delta,Moments.slot_eq,Function.comp_apply,map_add,map_sum]

def dilate (s : Word e) : H →+ H where
  toFun y := ∑ _j ∈ s, y
  map_zero' := by simp
  map_add' := by intros; simp only [sum_add_distrib]

lemma diag_as_sum (f : H → ℝ) (e : ℕ) : diag e f =
    ∑ s : Word e, Moments.sign s • (f ∘ dilate s) := by
  ext x
  simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,dilate,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,diag,pol,Propagate.delta,alt,Moments.slot_eq,zero_add,Moments.sign]

lemma points_cons_span (c : Params e H) (w : Word (e+1)) :
    Span (points c) (e+1) (slot w (Fin.cons c.2 c.1,0)) := by
  have ht (j : Fin (e+1)) : Span (points c) 1 ((Fin.cons c.2 c.1 : Fin (e+1) → H) j) := by
    cases j using Fin.cases with
    | zero => exact .atom (mem_points_base _)
    | succ j => simpa using Span.atom (mem_points_step c j)
  simpa using slot_span Span.zero ht w

lemma diag_at_base {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F)
    (c : Params e H) (hL : (e+1)*(e+1) ≤ 2^L) :
    N (e-1) (e+M) D (points c)
      (delta (diag e f) c.1 0 - delta (diag e f) c.1 c.2) := by
  rw [← zero_add c.2,← delta_cons]
  let t : Fin (e+1) → H := Fin.cons c.2 c.1
  change N _ _ _ _ (diffHom t 0 (diag e f))
  rw [diag_as_sum,map_sum]
  refine N.sum (m := e) (by simp [Word]) ?_
  intro s _
  rw [map_zsmul]
  have hh : N (e-1) M D (points c) (diffHom t 0 (f ∘ dilate s)) := by
    change N _ _ _ _ (delta (f ∘ dilate s) t 0)
    rw [delta_linear]
    refine hc _ hf _ _ ?_
    intro w
    have hu := (points_cons_span c w).smul s.card
    have hd : s.card ≤ e+1 := (show s.card ≤ e by simpa using card_le_univ s).trans (by omega)
    have he : slot w (dilate s ∘ t,dilate s 0) = dilate s (slot w (t,0)) := by
      simp only [Moments.slot_eq,map_add,map_sum,Function.comp_apply]
    rw [he]
    simpa [dilate] using hu.mono ((Nat.mul_le_mul_right _ hd).trans hL)
  simpa [zsmul_eq_mul] using hh.zsmul (a := Moments.sign s) (m := 0)
    (by simp [Moments.sign,abs_pow])

end Reduce
#print axioms Reduce.diag_origin
#print axioms Reduce.diag_at_base
end Cyclic.Orders.Agreement
end
