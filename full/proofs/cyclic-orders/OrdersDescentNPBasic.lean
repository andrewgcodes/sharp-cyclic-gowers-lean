import OrdersAgreementDefs
import OrdersDenomTruncate

/-! Basic operations on real-valued nil-polynomials. Changing the readout
costs no bits. The chosen lifts in the definition may be noncanonical. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Nil
open scoped Classical
set_option autoImplicit false
variable {H K : Type} [AddCommGroup H] [AddCommGroup K]
  {d e j L : ℕ} {f : H → ℝ}

namespace NP

/-- A one-dimensional torus in a specified positive weight. -/
def line (e : ℕ) (he : 1 ≤ e) : Model 1 where
  step := e
  w := fun _ => e
  positive _ := he
  degree _ := le_rfl
  sorted := monotone_const
  mul := (· + ·)
  assoc := add_assoc
  ordered _ _ _ := rfl
  law _ := by simp only [Pi.add_apply,sub_self]; exact .zero
  mul_integral := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b,by rw [Pi.add_apply,ha,hb,Int.cast_add]⟩

lemma line_chart (he : 1 ≤ e) (hL : 1 ≤ L) :
    (line e he).ChartBound ((2:ℝ)^L) := by
  have h₂ : (2:ℝ) ≤ 2^L := le_self_pow₀ (by norm_num) (by omega)
  have hi (x) : (line e he).inv x = -x :=
    (line e he).inv_unique (show x + -x = 0 from add_neg_cancel _)
  refine ⟨by linarith,?_,?_⟩
  · intro R hR x y v w _ _ _ _
    change ‖x + y - (v + w)‖ ≤ _
    rw [← sub_add_sub_comm]
    have hp := h₂.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hR (n := (line e he).step)))
    refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp
      (le_trans (norm_nonneg _) (le_max_left _ _))))
    exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm
  · intro R hR x y _ _
    rw [hi,hi,neg_sub_neg, norm_sub_rev]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR))

def trivialModel (e : ℕ) : Model 0 where
  step := e
  w := fun i => Fin.elim0 i
  positive i := Fin.elim0 i
  degree i := Fin.elim0 i
  sorted := fun {i} => Fin.elim0 i
  mul := (· + ·)
  assoc := add_assoc
  ordered _ _ _ := rfl
  law i := Fin.elim0 i
  mul_integral := fun _ _ i => Fin.elim0 i

lemma trivial_chart (e L : ℕ) : (trivialModel e).ChartBound ((2:ℝ)^L) := by
  refine ⟨one_le_pow₀ (by norm_num),?_,?_⟩
  · intro R hR x y u v _ _ _ _
    rw [Subsingleton.elim x u,Subsingleton.elim y v]
    simp only [sub_self,norm_zero,max_self,mul_zero,le_refl]
  · intro R hR x y _ _
    rw [Subsingleton.elim x y]
    simp only [sub_self,norm_zero,mul_zero,le_refl]

theorem const (H : Type) [AddCommGroup H] (e L : ℕ) (c : ℝ) :
    NP e L (fun _ : H => c) := by
  let G := trivialModel e
  exact ⟨0,Nat.zero_le _,G,rfl,trivial_chart e L,fun _ => 0,
    fun _ _ _ => ⟨_,Model.Cube.const G 0,fun _ => .refl _⟩,
    fun _ => by simp; positivity,fun _ => c,.const c,fun _ => rfl⟩

theorem integer (hL : 1 ≤ L) (z : H → ℤ) (hz : ∀ x, |z x| ≤ (2:ℤ)^L) :
    NP 1 L (fun x => (z x:ℝ)) := by
  let G := line 1 le_rfl
  let g := fun x : H => (fun _ : Fin 1 => (z x:ℝ))
  have hp : G.Polynomial g := by
    intro a x h
    refine ⟨_, Model.Cube.const G 0, fun v => ?_⟩
    rw [Model.EquivMod,G.inv_zero,G.zero_mul]
    exact fun _ => ⟨_,rfl⟩
  refine ⟨1,hL,G,rfl,line_chart le_rfl hL,g,hp,?_,_,Bin.Form.variable_at G 0,fun _ => rfl⟩
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(z x:ℝ)| ≤ _
  exact_mod_cast hz x

theorem comp_add (h : NP e L f) (φ : K →+ H) (b : H) :
    NP e L (fun x => f (b + φ x)) := by
  obtain ⟨d,hd,G,hs,hc,g,hg,hb,F,hF,he⟩ := h
  exact ⟨d,hd,G,hs,hc,_,hg.comp_add φ b,fun _ => hb _,F,hF,fun _ => he _⟩

theorem translate (h : NP e L f) (b : H) : NP e L (fun x => f (b+x)) :=
  h.comp_add (AddMonoidHom.id H) b

theorem comp (h : NP e L f) (φ : K →+ H) : NP e L (fun x => f (φ x)) := by
  simpa only [zero_add] using h.comp_add φ 0

theorem scale (h : NP e L f) (c : ℝ) : NP e L (fun x => c * f x) := by
  obtain ⟨d,hd,G,hs,hc,g,hg,hb,F,hF,he⟩ := h
  exact ⟨d,hd,G,hs,hc,g,hg,hb,_,hF.scale c,fun x => congrArg (c * ·) (he x)⟩

theorem neg (h : NP e L f) : NP e L (fun x => -f x) := by
  simpa only [neg_one_mul] using h.scale (-1)

lemma withStep_chart {G : Model d} {M : ℝ} (hc : G.ChartBound M) (he : G.step ≤ j) :
    (G.withStep j (fun i => (G.degree i).trans he)).ChartBound M := by
  let h := fun i => (G.degree i).trans he
  have hi (x) : (G.withStep j h).inv x = G.inv x :=
    (G.withStep j h).inv_unique (G.mul_inv x)
  refine ⟨hc.one,?_,?_⟩
  · intro R hR x y u v hx hy hu hv
    refine (hc.mul R hR x y u v hx hy hu hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR he)
      (zero_le_one.trans hc.one)) (le_trans (norm_nonneg _) (le_max_left _ _))
  · intro R hR x y hx hy
    rw [hi,hi]
    exact (hc.inv R hR x y hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR he) (zero_le_one.trans hc.one))
        (norm_nonneg _))

lemma withStep_form {G : Model d} {F : Vec d → ℝ} (hF : Bin.Form G e F)
    (h : ∀ i, G.w i ≤ j) : Bin.Form (G.withStep j h) e F := by
  induction hF with
  | const c => exact .const c
  | add _ _ ih ig => exact ih.add ig
  | var i _ ih => exact ih.var i
  | mono h _ ih => exact ih.mono h

theorem degree (h : NP e L f) (he : e ≤ j) : NP j L f := by
  obtain ⟨d,hd,G,hs,hc,g,hg,hb,F,hF,hval⟩ := h
  have hstep := hs.le.trans he
  let h' := fun i => (G.degree i).trans hstep
  exact ⟨d,hd,_,rfl,withStep_chart hc hstep,g,(G.toStep j h').polynomial hg,hb,
    F,(withStep_form hF h').mono he,hval⟩

#print axioms const
#print axioms integer
#print axioms comp_add
#print axioms degree
end NP
end Cyclic.Orders.Agreement
end
