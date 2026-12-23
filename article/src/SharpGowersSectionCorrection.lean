import SharpGowersSectionPhase

/-!
A periodic correction for a second derivative. Correct each coordinate
basis period and deduce the general lattice law by integer combinations.
This argument never divides by a value of the derivative.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}

open Gowers (delta)
open Finset

def secondTurn (P : Z d → Cover d m → ℝ) (a b : Cover d m) (n : Z d) :=
  (P n 0 - P n b) - (P n a - P n (a+b))

def lin (P : Z d → Cover d m → ℝ) (a b x : Cover d m) :=
  ∑ i, x.1 i * secondTurn P a b (Pi.single i 1)

def corrected (P : Z d → Cover d m → ℝ) (Q : Cover d m → ℂ)
    (a b x : Cover d m) :=
  Gowers.e (-(lin P a b x)) * delta a (delta b Q) x

def wave (M : Mat d m) (P : Z d → Cover d m → ℝ) (Q : Cover d m → ℂ) (a b : Cover d m) :=
  fun x : Ext M => corrected P Q a b (Ext.sectionRep x)

theorem phase_sub (x y : ℝ) :
    Gowers.e (x-y) = Gowers.e x * conj (Gowers.e y) := by
  rw [sub_eq_add_neg,Twist.phase_add,Gowers.e_neg]

theorem phase_turn (P : Z d → Cover d m → ℝ) (a b : Cover d m) (n : Z d) :
    Gowers.e (secondTurn P a b n) = secondPhase P a b n := by
  simp only [secondTurn,secondPhase,delta,zero_add,phaseFun,phase_sub]

theorem lin_add (P : Z d → Cover d m → ℝ) (a b x y : Cover d m) :
    lin P a b (x+y) = lin P a b x + lin P a b y := by
  simp only [lin,Prod.fst_add,Pi.add_apply,add_mul,sum_add_distrib]

theorem lin_basis (M : Mat d m) (P : Z d → Cover d m → ℝ) (a b : Cover d m) (i : Fin d) :
    lin P a b (lattice M (Pi.single i 1)) = secondTurn P a b (Pi.single i 1) := by
  unfold lin
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [lattice]
  · intro j _ hj; simp [lattice,hj]

theorem periods {V : Type} (g : Cover d m → V)
    (hs : ∀ i, Function.Periodic g (lattice M (Pi.single i 1))) (n : Z d) :
    Function.Periodic g (lattice M n) := by
  let L : Z d →+ Cover d m := AddMonoidHom.mk' (lattice M) (lattice_add M)
  have h (i) : Function.Periodic g (L (Pi.single i (n i))) := by
    have he : Pi.single i (n i) = (n i) • (Pi.single i 1 : Z d) := by
      rw [← Pi.single_smul]; simp
    rw [he,map_zsmul]
    exact (hs i).zsmul _
  have hsum (s : Finset (Fin d)) : Function.Periodic g (∑ i ∈ s, L (Pi.single i (n i))) := by
    induction s using Finset.induction_on with
    | empty => intro x; rw [sum_empty,add_zero]
    | @insert i s hi ih =>
      intro x
      rw [sum_insert hi,← add_assoc, ih _, h i _]
  have ht := hsum univ
  rw [← map_sum,univ_sum_single] at ht
  exact ht

theorem delta_product {X : Type} [AddCommGroup X] (f g : X → ℂ) (h x : X) :
    delta h (fun y => f y * g y) x = delta h f x * delta h g x := by
  simp only [delta,map_mul]; ring

theorem linear_phase {X : Type} [AddCommGroup X] {b : X → ℝ}
    (hb : ∀ x y, b (x+y) = b x + b y) (s x : X) :
    delta s (fun y => Gowers.e (b y)) x = conj (Gowers.e (b s)) := by
  rw [delta,hb,Twist.phase_add,map_mul,← mul_assoc,unit_right (Twist.phase_norm _),one_mul]

namespace Data
variable (h : Data M P Q)
include h

theorem periodic_corrected (a b : Cover d m) (n : Z d) :
    Function.Periodic (corrected P Q a b) (lattice M n) := by
  refine periods _ (fun i x => ?_) n
  rw [corrected,corrected,lin_add,lin_basis,neg_add,Twist.phase_add,
    Gowers.e_neg (secondTurn _ _ _ _),phase_turn,h.second_shift]
  linear_combination Gowers.e (-(lin P a b x)) * delta a (delta b Q) x *
    Twist.unit_cancel (secondPhase_norm P a b (Pi.single i 1))

theorem wave_lift (a b x : Cover d m) :
    wave M P Q a b (Ext.lift M x) = corrected P Q a b x := by
  obtain ⟨n,hn⟩ := same_lift (Ext.lift_sectionRep (Ext.lift M x))
  rw [wave,hn,h.periodic_corrected a b n x]

theorem wave_delta (a b z : Cover d m) (x : Ext M) :
    delta (Ext.lift M z) (wave M P Q a b) x =
      Gowers.e (lin P a b z) * delta z (delta a (delta b Q)) (Ext.sectionRep x) := by
  have he : x + Ext.lift M z = Ext.lift M (Ext.sectionRep x + z) := by
    rw [map_add,Ext.lift_sectionRep]
  rw [delta,he,h.wave_lift,wave]
  change delta z (corrected P Q a b) (Ext.sectionRep x) = _
  unfold corrected
  rw [delta_product,linear_phase (b := fun y => -lin P a b y)
    (by intro x y; rw [lin_add,neg_add]),Gowers.e_neg,Complex.conj_conj]

end Data
#print axioms Data.periodic_corrected
#print axioms Data.wave_delta
end Cyclic.Sharp.Lifted
