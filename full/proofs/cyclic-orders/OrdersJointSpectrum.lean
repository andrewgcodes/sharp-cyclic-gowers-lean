import OrdersGowersNearFour
import OrdersGowersExactFourExtract

/-! The frequency is chosen once, before all the line refinements.
Every refinement uses the original representative. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

open Gowers.Glue
open NearFour (Freiman)
namespace Spectrum
open U3.Analytic
variable {d p n : ℕ} [NeZero p]

def Lines (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p) (i : Fin (d+1)) :=
  ∀ a : X p d, Freiman (fun t => E (axis i a t)) (fun t => ((ξ (axis i a t)).val:ℝ)/p)

omit [NeZero p] in
lemma face_axis (i : Fin (d+1)) (a : X p d) (f : ZMod p → ℝ) (t : ZMod p) :
    faceFn f (axis i a t) = row (faceFn f a) t := by
  funext x
  apply Complex.ofReal_inj.mp
  have h := cube_split (fun _ y => (f y : ℂ)) (axis i a t) i x t
  rw [update_axis,← realFace_cast,← realFace_cast,realFace_axis,Complex.conj_ofReal] at h
  simpa only [row,faceFn,Complex.ofReal_mul,Complex.ofReal_prod,cube_real] using h

theorem refine_line (hn : 1 ≤ n) (i : Fin (d+1)) {f : ZMod p → ℝ} (hf : unit f)
    {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
    (he : eps n ≤ Cube.pr E) (hm : ∀ x, E x → eps n ≤ freqMass f x (ξ x)) :
    ∃ S, (∀ z, S z → E z) ∧ eps (1202*n) ≤ Cube.pr S ∧ Lines S ξ i := by
  let e : X p d × ZMod p ≃ X p (d+1) :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ZMod p) i)
  let U := fun a => eps (2*n) ≤ Cube.pr (fun t => E (axis i a t))
  have hsec (a : X p d) : ∃ D : ZMod p → Prop, (∀ t, D t → E (axis i a t)) ∧
      (U a → eps (600*(2*n)) ≤ Cube.pr D) ∧
      Freiman D (fun t => ((ξ (axis i a t)).val:ℝ)/p) := by
    by_cases ha : U a
    · have hface : unit (faceFn f a) := by
        rw [← realFace_axis i a f 0]
        exact realFace_bound i hf _
      obtain ⟨D,hd,hp,hF⟩ := NearFour.Spectrum.line (n := 2*n) (by omega)
        hface (fun t => E (axis i a t)) (fun t => ξ (axis i a t)) ha
        (fun t ht => by simpa only [freqMass,face_axis,mass] using
          (eps_le (by omega : n ≤ 2*n)).trans (hm _ ht))
      exact ⟨D,hd,fun _ => hp,hF⟩
    exact ⟨fun _ => False,fun _ h => h.elim,fun h => (ha h).elim,
      fun _ _ _ _ h => h.elim⟩
  choose D hD hd hF using hsec
  let S := fun x => D (eraseAxis i x) (x i)
  refine ⟨S,fun z hz => by simpa only [axis_erase] using hD _ _ hz,?_,?_⟩
  · rw [← Ordered.pr_bij e S]
    change _ ≤ Cube.pr (fun z : X p d × ZMod p => D (eraseAxis i (axis i z.1 z.2)) (axis i z.1 z.2 i))
    simp only [erase_axis,axis_same]
    rw [show 1202*n = 2*n + 600*(2*n) by omega,Ordered.eps_add']
    have hp : eps n ≤ Cube.pr (fun z : X p d × ZMod p => E (axis i z.1 z.2)) :=
      he.trans_eq (Ordered.pr_bij e E).symm
    have hu : eps (2*n) ≤ Cube.pr U := Ordered.prune_both
      (P:=fun z : X p d × ZMod p => E (axis i z.1 z.2)) (l:=n) hn hp
    exact (mul_le_mul_of_nonneg_right hu (eps_pos (600*(2*n))).le).trans (Cube.pr_partial U D hd)
  intro a
  simp only [S,erase_axis,axis_same]
  exact hF a

theorem refine_all {f : ZMod p → ℝ} (hf : unit f) (I : Finset (Fin (d+1)))
    (hn : 1 ≤ n) {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
    (he : eps n ≤ Cube.pr E) (hm : ∀ x, E x → eps n ≤ freqMass f x (ξ x)) :
    ∃ S, (∀ z, S z → E z) ∧ eps (1202^I.card*n) ≤ Cube.pr S ∧ ∀ i ∈ I, Lines S ξ i := by
  induction I using Finset.induction_on generalizing n E with
  | empty => exact ⟨E,fun _ h => h,by simpa using he,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨D,hD,hp,hl⟩ := refine_line hn i hf he hm
    obtain ⟨S,hS,hq,hs⟩ := ih (by omega : 1 ≤ 1202*n) hp
      (fun z hz => (eps_le (by omega : n ≤ 1202*n)).trans (hm _ (hD z hz)))
    refine ⟨S,fun z hz => hD _ (hS _ hz),?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
      exact hq
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · intro a x y z w hx hy hz hw eq
      exact hl a x y z w (hS _ hx) (hS _ hy) (hS _ hz) (hS _ hw) eq
    exact hs j hj

def cost (d : ℕ) := 1202^(d+1) * (2^(d+3)*2+4)

theorem select (d : ℕ) {f : ZMod p → ℝ} (hf : unit f) (hn : 1 ≤ n)
    (hu : eps n ≤ U (d+3) (fun x => (f x:ℂ))) :
    ∃ (E : X p (d+1) → Prop) (ξ : X p (d+1) → ZMod p), eps (cost d*n) ≤ Cube.pr E ∧
      (∀ i, Lines E ξ i) ∧ ∀ x, E x → eps (cost d*n) ≤ freqMass f x (ξ x) := by
  let j := n*2^(d+3)
  let m := (2^(d+3)*2+4)*n
  have h : eps j ≤ ip (S (d:=d+2) f) (S f) := by
    rw [ip_self,energy,S_sq,show j = n*2^(d+3) from rfl,eps_pow]
    exact pow_le_pow_left₀ (eps_pos _).le hu _
  obtain ⟨D,ξ,hD,hξ⟩ := choose_graph (0 : Fin (d+2)) hf (S_unit hf) (eps_pos _) h
  have hm : m = j*2 + 4*n := by unfold m j; ring
  have hd : eps m ≤ Cube.pr D := by
    apply (eps_le (by omega : j+2 ≤ m)).trans
    rw [Ordered.eps_add',show eps 2 = 1/4 by norm_num [eps]]
    rw [← div_eq_mul_one_div]
    exact hD
  have hh (x) (hx : D x) : eps m ≤ freqMass f x (ξ x) := by
    apply (eps_le (by omega : j*2+4 ≤ m)).trans
    rw [Ordered.eps_add',eps_pow,show eps 4 = 1/16 by norm_num [eps]]
    rw [← div_eq_mul_one_div]
    exact (hξ x hx).1
  obtain ⟨E,hE,hp,hF⟩ := refine_all hf univ (by omega : 1 ≤ m) hd hh
  rw [card_univ,Fintype.card_fin] at hp
  have e : cost d*n = 1202^(d+1)*m := Nat.mul_assoc ..
  rw [e]
  refine ⟨E,ξ,hp,fun i => hF i (mem_univ _),fun x hx => ?_⟩
  exact (eps_le (Nat.le_mul_of_pos_left m (by positivity))).trans (hh _ (hE _ hx))

#print axioms refine_line
#print axioms refine_all
#print axioms select
end Spectrum
end Cyclic.Orders.Joint
end
