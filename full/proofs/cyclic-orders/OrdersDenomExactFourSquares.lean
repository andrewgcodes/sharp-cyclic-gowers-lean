import OrdersDenomExactFourSplit
import OrdersRectExactFourForms

/-! The original separate Freiman equations kill every period arising
on a line square. The resulting coordinates are genuine real Freiman
maps on both retained sections. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Periods
open Finset Anchor
open scoped Classical
set_option autoImplicit false
variable {p n d l r s B : ℕ} {U : Vec d}

def forms (F : Frame n B U l) (Q : Fin d → BiAffine r s) (i : Fin l) :=
  Pivot.combine (fun j => F.axis (Pi.single j 1) i) Q

lemma forms_eval (F : Frame n B U l) (Q : Fin d → BiAffine r s)
    (i : Fin l) (x : Vec r) (y : Vec s) :
    (forms F Q i).eval x y = F.axis (fun j => (Q j).eval x y) i := by
  have he (v : Vec d) : (∑ j, F.axis (Pi.single j 1) i * v j) = F.axis v i := by
    have hv : (∑ j, v j • (Pi.single j 1 : Vec d)) = v := by
      ext a
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    exact Eq.trans (show _ = F.axis (∑ j, v j • (Pi.single j 1 : Vec d)) i by
      rw [map_sum,Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm])
      (by rw [hv])
  rw [forms,Pivot.eval_combine]
  exact he _

lemma forms_congr (F : Frame n B U l) (Q : Fin d → BiAffine r s)
    {x : Vec r} {y : Vec s} {v : Vec d}
    (hv : ∀ j, ∃ z : ℤ, v j - (Q j).eval x y = z) (i : Fin l) :
    ∃ m : ℤ, F.axis v i - (forms F Q i).eval x y = m := by
  choose z hz using hv
  have he : v - (fun j => (Q j).eval x y) = realZ z := funext hz
  rw [forms_eval,← Pi.sub_apply,← map_sub,he]
  exact F.integral z i

lemma line (F : Frame n B U l) {S : ZMod p → Prop} {q P : ZMod p → ℝ}
    {Q : Fin d → ZMod p → ℝ} {v : ZMod p → Vec d}
    (hq : Freiman S q) (hP : Freiman S P) (hQ : ∀ i, Freiman S (Q i))
    (hv : ∀ a, S a → ∀ i, |v a i| ≤ (2:ℝ)^n)
    (hc : ∀ a, S a → ∀ i, ∃ z : ℤ, v a i - Q i a = z)
    (he : ∀ a, S a → q a = P a + dot U (v a)) :
    Freiman S (fun a => F.axis (v a)) := by
  intro a b c e ha hb hc' hd heq
  have h0 : dot U (v a+v b-(v c+v e)) = 0 := by
    have h := hq a b c e ha hb hc' hd heq
    rw [he _ ha,he _ hb,he _ hc',he _ hd] at h
    rw [map_sub,map_add,map_add]
    linarith only [h,hP _ _ _ _ ha hb hc' hd heq]
  have hz (i) : ∃ z : ℤ, (v a+v b-(v c+v e)) i = z := by
    obtain ⟨x,hx⟩ := hc a ha i
    obtain ⟨y,hy⟩ := hc b hb i
    obtain ⟨u,hu⟩ := hc c hc' i
    obtain ⟨w,hw⟩ := hc e hd i
    refine ⟨x+y-(u+w),?_⟩
    simp only [Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
    linarith only [hx,hy,hu,hw,hQ i _ _ _ _ ha hb hc' hd heq]
  choose z hz using hz
  have hvz : v a+v b-(v c+v e) = realZ z := funext hz
  have hbz (i) : (z i).natAbs ≤ 2^(n+2) := by
    have h : |(z i:ℝ)| ≤ (2:ℝ)^(n+2) := by
      rw [← hz,Pi.sub_apply,Pi.add_apply,Pi.add_apply,pow_add]
      exact (abs_sub _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add (hv _ ha i) (hv _ hb i)))
        ((abs_add_le _ _).trans (add_le_add (hv _ hc' i) (hv _ hd i)))).trans_eq (by ring))
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
    exact_mod_cast h
  rw [hvz] at h0
  have h := F.vanish z hbz h0
  rwa [← hvz,map_sub,map_add,map_add,sub_eq_zero] at h

def flip (P : BiAffine r s) : BiAffine s r :=
  ⟨P.const,P.right,P.left,P.bil.flip⟩

lemma eval_flip (P : BiAffine r s) (z : Vec r) (y : Vec s) :
    (flip P).eval y z = P.eval z y := by
  simp only [flip,BiAffine.eval,LinearMap.flip_apply]
  abel

lemma separate {S : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → ℝ}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    (F : Frame n B U l) (P : BiAffine r s) (Q : Fin d → BiAffine r s)
    (hq : Separate S q) (hz : Freiman (fun a => ∃ x, S (a,x)) Z)
    (hy : Freiman (fun x => ∃ a, S (a,x)) Y)
    {v : ZMod p → ZMod p → Vec d}
    (hv : ∀ a x, S (a,x) → ∀ i, |v a x i| ≤ (2:ℝ)^n)
    (hc : ∀ a x, S (a,x) → ∀ i, ∃ z : ℤ, v a x i - (Q i).eval (Z a) (Y x) = z)
    (he : ∀ a x, S (a,x) → q a x = P.eval (Z a) (Y x) + dot U (v a x)) :
    Separate S (fun a x => F.axis (v a x)) := by
  constructor
  · intro a
    have hy' : Freiman (fun x => S (a,x)) Y := fun _ _ _ _ h₁ h₂ h₃ h₄ =>
      hy _ _ _ _ ⟨a,h₁⟩ ⟨a,h₂⟩ ⟨a,h₃⟩ ⟨a,h₄⟩
    have hh (R : BiAffine r s) : Freiman (fun x => S (a,x))
        (fun x => R.eval (Z a) (Y x)) := by
      simpa only [eval_flip] using Axis.freiman_eval hy' (flip R) (Z a)
    exact line F (hq.1 a) (hh P) (fun i => hh (Q i)) (hv a) (hc a) (he a)
  intro x
  have hz' : Freiman (fun a => S (a,x)) Z := fun _ _ _ _ h₁ h₂ h₃ h₄ =>
    hz _ _ _ _ ⟨x,h₁⟩ ⟨x,h₂⟩ ⟨x,h₃⟩ ⟨x,h₄⟩
  exact line F (hq.2 x) (Axis.freiman_eval hz' P (Y x))
    (fun i => Axis.freiman_eval hz' (Q i) (Y x)) (fun a => hv a x)
    (fun a => hc a x) (fun a => he a x)

#print axioms forms_congr
#print axioms separate
end Cyclic.Orders.NearFour.Exact.Periods
end
