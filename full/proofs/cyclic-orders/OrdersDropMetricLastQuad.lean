import OrdersDropMetricSpan
import OrdersCoefficientsProject
import OrdersCoefficientsOne
import OrdersCoefficientsTable
import OrdersOrderedQuad
import OrdersOrderedMetricBasic
import OrdersOrderedLift
import OrdersNetworkUses

noncomputable section
namespace Cyclic.Orders.Drop.Metric.Last
open Finset Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
open Short Network.RankBound

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {n t d e L l : ℕ} {S : H → Prop} {f : H → V} {B : Balls V}
  {P : Fin e → V}

def Palette (B : Balls V) (n : ℕ) (f : H → V) :=
  ∃ G : Ordered.Idx n → V, ∀ a b, ∃ i, B.near n (f a+f b-f (a+b)-G i)

lemma matched (hf : Palette B n f) (hn : 2 ≤ n) (hl : n ≤ l) (hs : eps l ≤ pr S) :
    eps (12*l) ≤ pr (Coefficients.quad (B.near (n+n)) S f) := by
  obtain ⟨G,h⟩ := hf
  choose k hk using h
  let u : Ordered.Idx n ↪ Ordered.Idx l := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hl)
  obtain hp := many_quads (fun a b => u (k a b)) (fun a (_ : Unit) => S a)
    (show 1 ≤ l by omega) (hs.trans_eq (pr_pad S Unit).symm)
  refine hp.trans (pr_mono ?_)
  rintro ⟨a,b,c⟩ ⟨he,hw⟩
  obtain ⟨_,ha,hb,hc,hd⟩ := pr_exists ((epos _).trans_le hw)
  refine ⟨ha,hb,hc,hd,?_⟩
  have hh := B.minus (hk a b) (hk c (a+b-c))
  have he' : k a b = k c (a+b-c) := u.injective he
  rw [he',add_sub_cancel,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hh
  simpa only [sub_add_eq_sub_sub] using hh

lemma exactExtend (hl : 1 ≤ l) (v : H → X d) (hv : ∀ x, SmallVec (2^L) (v x))
    (he : eps l ≤ pr (Coefficients.quad (fun x => x = 0) S v)) :
    ∃ Y : H → X d, Regular (extendCost*l) Y ∧
      (∀ x, SmallVec (2^(L+L+1+L+1)) (Y x)) ∧
      eps (extendCost*l) ≤ pr (fun x => S x ∧ Y x = v x) := by
  have b : Bounds (fun (_ : ℕ) (x : X d) => x = 0) :=
    ⟨fun _ => rfl,fun hx _ => hx,by rintro _ _ _ _ rfl rfl; simp,by rintro _ _ _ _ rfl rfl; simp⟩
  have a : Bounds (fun (_ : ℕ) (_ : X d) => True) :=
    ⟨fun _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨Y,_,⟨G,_,hg⟩,hY,hy⟩ :=
    a.extend b hl S v (fun _ _ => trivial) (b.episodes _ _ he)
  refine ⟨Y,⟨G,fun x y => ?_⟩,fun x => ?_,hY⟩
  · obtain ⟨i,hi⟩ := hg x y
    exact ⟨i,sub_eq_zero.mp hi⟩
  · obtain ⟨p,q,z,_,_,_,hz⟩ := hy x
    have h (i) : RBox L (std d) (v i) := (standard _).mpr (hv i)
    rw [hz,sub_eq_add_neg]
    exact (standard _).mp (((h p).add (h q).neg).add (h z))

variable [Module ℚ V]

omit [Fintype H] in
lemma quadruple (v : H → X d) (hv : ∀ x, SmallVec (2^L) (v x))
    (M : Mat d V) (he : ∀ x, S x → B.near t (f x - M (v x)))
    {w : Trio H} (hw : Coefficients.quad (Thick B t (RBox L P)) S f w) :
    let u := v w.1+v w.2.1-v w.2.2-v (w.1+w.2.1-w.2.2)
    SmallVec (2^(L+L+1+L+1+L+1)) u ∧ Thick B (5*t) (RBox L P) (M u) := by
  rcases w with ⟨a,b,c⟩
  obtain ⟨ha,hb,hc,hd,hq⟩ := hw
  have h (i) : RBox L (std d) (v i) := (standard _).mpr (hv i)
  refine ⟨?_,?_⟩
  · simp only [sub_eq_add_neg]
    exact (standard _).mp ((((h a).add (h b)).add (h c).neg).add (h (a+b + -c)).neg)
  · obtain ⟨u,hu,hb'⟩ := hq
    have hh := B.minus hb' (B.minus (B.minus (B.triangle (he _ ha) (he _ hb))
      (he _ hc)) (he _ hd))
    rw [show t+(t+t+t+t) = 5*t by omega] at hh
    refine ⟨u,hu,?_⟩
    convert hh using 1
    simp only [map_add,map_sub]
    abel

omit [Module ℚ V] in
lemma all_errors (hf : Palette B n f) (hn : 2 ≤ n)
    {g : H → V} (hg : Regular l g) (he : eps l ≤ pr (fun x => B.near l (f x - g x))) :
    ∃ G : Ordered.Idx (10*(n+l)) → V, ∀ x, ∃ i, B.near (10*(n+l)) (f x - g x - G i) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  let h := le_refl (n+l)
  refine (bounds B).atom (by omega : 1 ≤ n+l) (fun x => f x-g x)
    (fun i => P (pairDecode h i).1 - Q (pairDecode h i).2) (fun x y => ?_)
    ((emono (by omega)).trans (he.trans (pr_mono fun _ hx => B.mono (by omega) hx)))
  obtain ⟨i,hi⟩ := hP x y
  obtain ⟨j,hj⟩ := hQ x y
  obtain ⟨a,ha⟩ := pair_surj h (i,j)
  refine ⟨a,?_⟩
  rw [ha]
  convert B.mono (Nat.le_add_right n l) hi using 1
  simp only [← hj]
  abel

end Cyclic.Orders.Drop.Metric.Last
end
