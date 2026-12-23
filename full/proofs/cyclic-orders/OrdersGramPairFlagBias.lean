import OrdersGramPairFlagLocal

/-! The coefficient left at the base point is F(x) times the
conjugate of F(x+t). No reality assumption enters the comparison. -/
noncomputable section
namespace Cyclic.Orders.Flag.Gram
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open GramPair (Bil mul_bdd skew)
variable {p m d : ℕ}

def orient (F : ZMod p → ℂ) (x t : ZMod p) : ℂ := F x * conj (F (x+t))

def probe (guard g : ZMod p → ℂ) (a : ZMod p) : ℂ := guard a * g a

lemma orient_bound {F : ZMod p → ℂ} (hF : Bdd F) (x t : ZMod p) :
    ‖orient F x t‖ ≤ 1 :=
  mul_bdd (hF x) (by rw [Complex.norm_conj]; exact hF _)

def trial [NeZero p] (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m)
    (guard : ZMod p → ℂ) (w : ZMod p → ℝ) (F : ZMod p → ℂ) (x : ZMod p) : ℝ :=
  (GramPair.pair (GramPair.avg w (orient F x) (pos γ B b guard (fun a => F (x+a))))
    (probe guard (fun a => F (x+a)))).re

lemma trial_eq [NeZero p] (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m)
    (guard : ZMod p → ℂ) (w : ZMod p → ℝ) (F : ZMod p → ℂ) :
    (𝔼 a, ‖guard a‖^2 * (𝔼 y, (w y:ℂ) *
      (autocorr (fun x => conj (F x) * F (x+a)) y * e (-B (Test.vec γ y) (b a)))).re) =
      𝔼 x, trial γ B b guard w F x := by
  simp only [trial,GramPair.pair,GramPair.avg,autocorr,expect_mul,mul_expect,Complex.re_expect]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun t _ => expect_congr rfl fun x _ => ?_
  have hre (r : ℝ) (z : ℂ) : r * z.re = ((r:ℂ)*z).re := by simp [Complex.mul_re]
  rw [hre]
  apply congrArg Complex.re
  simp only [orient,pos,GramPair.forward,probe,map_mul,starRingEnd_self_apply,Complex.ofReal_one,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,add_right_comm x t a,← add_assoc x a t]
  ring

theorem single {p m d j n L : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {w : ZMod p → ℝ} {F : ZMod p → ℂ}
    {b : ZMod p → Vec m} {guard : ZMod p → ℂ}
    (B : Bil m) (hj : 1 ≤ j) (hn : 8*j ≤ n)
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Bdd F)
    (hb : Stable ((2:ℝ)^j) b guard) (hc : ∀ a, Congruent γ a (b a))
    (h : eps j ≤ 𝔼 a, ‖guard a‖^2 * (𝔼 y, (w y:ℂ) *
      (autocorr (fun x => conj (F x) * F (x+a)) y * e (-B (Test.vec γ y) (b a)))).re) :
    ∃ c d : ZMod p → ℂ, (∀ t, ‖c t‖ ≤ 1) ∧ (∀ v, ‖d v‖ ≤ 1) ∧
      eps (8*j) ≤ ‖𝔼 t, 𝔼 v, (w t:ℂ) * (w v:ℂ) * c t * d v *
        e (B (Test.vec γ t) (Test.vec γ v) - B (Test.vec γ v) (Test.vec γ t))‖ := by
  rw [trial_eq] at h
  obtain ⟨x,_,hx⟩ := exists_le_of_le_expect univ_nonempty h
  let g := fun a => F (x+a)
  let U := pos γ B b guard g
  let V := neg γ B b guard g
  let c := orient F x
  let d' := fun v => conj (c v)
  have hg : Bdd g := fun a => hf (x+a)
  have hU (t a) : ‖U t a‖ ≤ 1 := pos_bound hb.2.2.1 hg t a
  have hV (t a) : ‖V t a‖ ≤ 1 := neg_bound hb.2.2.1 hg t a
  have hct : ∀ t, ‖c t‖ ≤ 1 := orient_bound hf x
  have hd (v) : ‖d' v‖ ≤ 1 := by
    rw [show d' v = conj (c v) from rfl,Complex.norm_conj]; exact hct v
  have hp : Bdd (probe guard g) := fun a => mul_bdd (hb.2.2.1 a) (hg a)
  have hlo : eps j ^ 2 ≤ ‖GramPair.test w c d' (fun t v => GramPair.pair (U t) (U v))‖ :=
    GramPair.amplify hp (eps_pos j).le hx
  have hcomp := GramPair.compare (fun t => (hw.pos t).le) hw.mean hct hd
    (show 0 ≤ 6*((2:ℝ)^j * eps n) from by have := eps_pos n; positivity)
    hw.leakage (K := fun t v => GramPair.pair (U t) (U v))
    (J := fun t v => skew γ B t v * GramPair.pair (V v) (V t))
    (fun t v => GramPair.pair_bdd (hU t) (hU v))
    (fun t v => mul_bdd (GramPair.exp_unit _).le (GramPair.pair_bdd (hV v) (hV t)))
    (fun _ _ ht hv => local_gram B (by positivity) (eps_pos n).le hb hc hg ht hv)
  obtain ⟨a,b',ha,hb',hfz⟩ := GramPair.freeze w hct hV (skew γ B)
  refine ⟨a,b',ha,hb',le_trans ?_ hfz⟩
  change eps (8*j) ≤ ‖GramPair.test w c d' (fun t v => skew γ B t v * GramPair.pair (V v) (V t))‖
  linarith only [hlo,hcomp,GramPair.scale hj hn]

#print axioms trial_eq
#print axioms single
end Cyclic.Orders.Flag.Gram
end
