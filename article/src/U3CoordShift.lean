import U3CoordProduct
import Mathlib.Tactic.Group

/-! Periodicity and affine changes to the orbit, with a common generator for
all readouts. Only the bounded part of a translation affects the Lipschitz norm. -/
noncomputable section
namespace Cyclic.U3.H
open Coord
set_option autoImplicit false
variable {d N : ℕ} {g : H d} {L A : ℝ} {F : H d → ℂ}

lemma pow_s (g : H d) (n : ℕ) (i : Fin d) : (g^n).s i = (n:ℝ)*g.s i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_s,Pi.add_apply,ih,Nat.cast_succ]; ring
lemma pow_t (g : H d) (n : ℕ) (i : Fin d) : (g^n).t i = (n:ℝ)*g.t i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_t,Pi.add_apply,ih,Nat.cast_succ]; ring
lemma pow_z (g : H d) (n : ℕ) (i : Fin d) : (g^n).z i =
    (n:ℝ)*g.z i + (n:ℝ)*(n-1)/2 * (g.t i*g.s i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_z,Pi.add_apply,Pi.add_apply,Pi.mul_apply,ih,pow_t,Nat.cast_succ]
    ring

lemma Linear.mod (hg : Linear N g) (n : ℕ) : EquivMod (g^(n%N)) (g^n) := by
  have h : g^n = g^(n%N) * (g^N)^(n/N) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [h]
  exact equiv_mul _ (Lattice.pow hg _)

lemma Linear.pow (hg : Linear N g) (n : ℕ) : Linear N (g^n) := by
  rw [Linear,← pow_mul,Nat.mul_comm,pow_mul]
  exact Lattice.pow hg _

lemma Linear.conjugate (hg : Linear N g) {q : H d} (hq : Lattice q) :
    Linear N (q*g*q⁻¹) := by
  have he (n : ℕ) : (q*g*q⁻¹)^n = q*g^n*q⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ]; group
  rw [Linear,he]
  exact (hq.mul hg).mul hq.inv

lemma bounded_rep (q : H d) : ∃ a b : H d, ‖a‖ ≤ 1 ∧ Lattice b ∧ a*b = q := by
  obtain ⟨u,hu,hb⟩ := (model d).fundamental q.pack
  have he : EquivMod (read u) q := by simpa using equiv_read.mpr hu.symm
  obtain ⟨b,hb',e⟩ := equiv_iff.mp he
  exact ⟨read u,b,by rw [norm_read]; exact hb.norm_le,hb',e⟩

lemma conj_norm (q b : H d) {R : ℝ} (hs : ‖q.s‖ ≤ R) (ht : ‖q.t‖ ≤ R) :
    ‖q*b*q⁻¹‖ ≤ (1+2*R)*‖b‖ := by
  have hr := (norm_nonneg _).trans hs
  have hb := b.nonneg
  have h : ‖b‖ ≤ (1+2*R)*‖b‖ := le_mul_of_one_le_left hb (by linarith)
  apply norm_le (by positivity)
  · intro i; simpa using (b.abs_s i).trans h
  · intro i; simpa using (b.abs_t i).trans h
  intro i
  have he : (q*b*q⁻¹).z i = b.z i + q.t i * b.s i - b.t i * q.s i := by simp; ring
  have h1 := mul_le_mul ((abs_coord_le _ i).trans ht) (b.abs_s i) (abs_nonneg _) hr
  have h2 := mul_le_mul (b.abs_t i) ((abs_coord_le _ i).trans hs) (abs_nonneg _) hb
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul]
  linarith [b.abs_z i]

lemma dist_shift (q x y : H d) {R : ℝ} (hs : ‖q.s‖ ≤ R) (ht : ‖q.t‖ ≤ R) :
    dist (q*x) (q*y) ≤ (1+2*R)*dist x y := by
  have hr := (norm_nonneg _).trans hs
  refine map_bound (f := fun x => q*x) (by positivity) (fun h => h.mul_left q) ?_ _ _
  intro b x
  have h := dist_step (q*b*q⁻¹) (q*x)
  rw [show q*b*q⁻¹*(q*x) = q*(b*x) by group] at h
  exact h.trans (conj_norm q b hs ht)

lemma Decoder.left (hF : Decoder A L F) (hL : 0 ≤ L) {q : H d} (hq : ‖q‖ ≤ 1) :
    Decoder A (L*3) (fun x => F (q*x)) := by
  refine ⟨fun _ => hF.1 _,fun x y => ?_⟩
  have hd := dist_shift q x y (q.norm_s.trans hq) (q.norm_t.trans hq)
  rw [mul_assoc]
  exact (hF.2 _ _).trans (mul_le_mul_of_nonneg_left (by norm_num at hd; exact hd) hL)

theorem offset (q g : H d) (hg : Linear N g) :
    ∃ g' : H d, Linear N g' ∧ ∀ {L : ℝ} {F : H d → ℂ}, Decoder 1 L F → 0 ≤ L →
      ∃ F', Decoder 1 (L*3) F' ∧ ∀ n : ℕ, F' (g'^n) = F (q*g^n) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := bounded_rep q
  refine ⟨_,hg.conjugate hb,fun hF hL => ⟨_,hF.left hL ha,?_⟩⟩
  intro n
  have he : (b*g*b⁻¹)^n = b*g^n*b⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ]; group

  rw [he]
  simpa only [mul_assoc] using hF.invariant (a*b*g^n) b⁻¹ hb.inv

variable [NeZero N]

lemma Linear.natCast (hg : Linear N g) (n : ℕ) :
    EquivMod (g.orbit (n : ZMod N)) (g^n) := by
  rw [orbit,ZMod.val_natCast]
  exact hg.mod n

lemma Linear.orbit_add (hg : Linear N g) (a b : ZMod N) :
    EquivMod (g.orbit (a+b)) (g.orbit a * g.orbit b) := by
  rw [orbit,orbit,orbit,← pow_add,ZMod.val_add]
  exact hg.mod _

lemma Linear.affine (hg : Linear N g) (a b n : ZMod N) :
    EquivMod (g.orbit (a+b*n)) (g.orbit a * (g^b.val)^n.val) := by
  have h := hg.natCast (a.val + b.val*n.val)
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,pow_add,pow_mul] at h
  exact h

theorem translate (hF : Decoder 1 L F) (hL : 0 ≤ L) (hg : Linear N g) (t : ZMod N) :
    ∃ g' : H d, ∃ F', Linear N g' ∧ Decoder 1 (L*3) F' ∧
      ∀ x : ZMod N, F' (g'.orbit x) = F (g.orbit (x-t)) := by
  obtain ⟨g',hg',hf⟩ := offset (g.orbit (-t)) g hg
  obtain ⟨F',hF',e⟩ := hf hF hL
  refine ⟨g',F',hg',hF',fun x => ?_⟩
  rw [orbit,e,sub_eq_neg_add]
  exact (hF.eq (hg.orbit_add _ _)).symm

theorem restrict (hg : Linear N g) (a b : ZMod N) :
    ∃ g' : H d, Linear N g' ∧ ∀ {L : ℝ} {F : H d → ℂ}, Decoder 1 L F → 0 ≤ L →
      ∃ F', Decoder 1 (L*3) F' ∧ ∀ n : ZMod N, F' (g'.orbit n) = F (g.orbit (a+b*n)) := by
  obtain ⟨g',hg',hh⟩ := offset (g.orbit a) _ (hg.pow b.val)
  refine ⟨g',hg',fun hF hL => ?_⟩
  obtain ⟨F',hF',e⟩ := hh hF hL
  refine ⟨F',hF',fun n => ?_⟩
  rw [orbit,e]
  exact (hF.eq (hg.affine _ _ _)).symm

#print axioms offset
#print axioms translate
#print axioms restrict
end Cyclic.U3.H
