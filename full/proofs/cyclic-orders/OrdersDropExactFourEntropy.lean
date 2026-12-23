import OrdersDropExactFourDefs

/-! Condition the two first draws on their noisy totals and use an
independent error in the entropy comparison. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Fresh
open Law

variable {G : Type} [Fintype G] [AddCommGroup G]

lemma fresh_entropy (P Q R S E : Law G) :
    (P.link Q).avg (fun z => (R.link S).avg
      (fun w => (((P.posterior Q z).dif (R.posterior S w)).conv E).H)) +
      ((P.link Q).dif (R.link S)).H ≤ ((P.dif R).conv E).H + ((Q.dif S).conv E).H := by
  let q := (P.prod Q).prod (R.prod S)
  let X := fun i : (G × G) × G × G => i.1.1-i.2.1
  let Y := fun i : (G × G) × G × G => i.1.2-i.2.2
  let T := fun i : (G × G) × G × G => (delta i.1,delta i.2)
  let U := fun i : (G × G) × G × G => delta i.1-delta i.2
  let J := observe X
  let K := observe Y
  let W := U ∘ (@Prod.fst ((G × G) × G × G) G)
  let k := fun z : G × G => (P.posterior Q z.1).dif (R.posterior S z.2)
  have hk : q.kernel X T k := by
    have h := q.kernel_comp _ _ _ ((P.prod Q).kernel_prod (R.prod S) Prod.fst Prod.fst delta delta)
      (fun a => a.1-a.2)
    have e (u v : Law G) : (u.prod v).map (fun a => a.1-a.2) = u.dif v := by
      apply avg_ext
      intro f
      simp
    simp only [e] at h
    exact h
  have hk' : (q.prod E).kernel J (T ∘ Prod.fst) (fun z => (k z).conv E) := by
    rw [kernel_iff] at *
    intro f
    simpa only [J,avg_prod,avg_conv,avg_const,Function.comp_apply,observe] using
      hk (fun t x => E.avg fun e => f t (x+e))
  have ht : (q.prod E).cond J (T ∘ Prod.fst) = (P.link Q).avg (fun z => (R.link S).avg
      (fun w => (((P.posterior Q z).dif (R.posterior S w)).conv E).H)) := by
    rw [cond_kernel _ _ _ _ hk']
    simp only [avg_prod,Function.comp_apply,avg_const,q,k,link,T,avg_map]
  have hu : (q.prod E).ent W = ((P.link Q).dif (R.link S)).H := by
    unfold ent
    congr 1
    apply avg_ext
    intro f
    simp [q,W,U,link]
  have he : (q.prod E).ent (J ⊗ᵥ W) = (q.prod E).ent (J ⊗ᵥ K) := by
    have h (i) : W i = K i - J i := by
      dsimp [U,Y,X,delta,W,J,K,observe]
      abel
    apply ent_eq
    intro i j
    rw [pair_eq_iff,pair_eq_iff,h,h]
    exact and_congr_right fun hh => by rw [hh]; simp
  have hx : (q.prod E).ent J = ((P.dif R).conv E).H := by
    unfold ent
    congr 1
    apply avg_ext
    intro f
    simp [q,J,X,observe]
  have hy : (q.prod E).ent K = ((Q.dif S).conv E).H := by
    unfold ent
    congr 1
    apply avg_ext
    intro f
    simp [q,K,Y,observe]
  have hd : determines (T ∘ Prod.fst) W := fun i j e => congrArg (fun a : G × G => a.1 - a.2) e
  rw [← ht,← hu,← hx,← hy]
  apply le_trans (add_le_add_left ((q.prod E).cond_le_cond J hd) _)
  rw [Law.cond,sub_add_cancel,he]
  exact (q.prod E).subadd _ _

def score (Z : Law G) (p : Law G × Law G) : ℝ :=
  1000 * ((p.1.dif p.2).conv (Z.dif Z)).H - 501 * (p.1.H + p.2.H)

def Opt (A : Finset G) (Z X Y : Law G) :=
  U3Network.On A X ∧ U3Network.On A Y ∧ ∀ P Q : Law G, U3Network.On A P → U3Network.On A Q →
    score Z (X,Y) ≤ score Z (P,Q)

lemma score_cont (Z : Law G) : Continuous (score Z) := by
  refine Continuous.sub (continuous_const.mul ?_) (continuous_const.mul
    ((Law.H_cont Prod.fst continuous_fst).add (Law.H_cont Prod.snd continuous_snd)))
  apply H_comp
  intro z
  let M := Z.dif Z
  have h (a : Law G × Law G) : ((a.1.dif a.2).conv M).mass z =
      ∑ x, a.1.mass x * ∑ y, a.2.mass y * M.avg (fun u => if x-y+u=z then 1 else 0) := by
    have hh := ((a.1.dif a.2).conv M).avg_ite (fun x => x) z
    rw [map_id,avg_conv,avg_dif] at hh
    exact hh.symm
  change Continuous (fun a : Law G × Law G => ((a.1.dif a.2).conv M).mass z)
  simp_rw [h]
  apply continuous_finsetSum
  intro x _
  refine ((mass_cont x).comp continuous_fst).mul ?_
  apply continuous_finsetSum
  intro y _
  exact ((mass_cont y).comp continuous_snd).mul continuous_const

lemma optimum {A : Finset G} (ha : A.Nonempty) (Z : Law G) :
    ∃ X Y, Opt A Z X Y := by
  have hu := uniform_on ha
  obtain ⟨z,hz,h⟩ := ((compact_on A).prod (compact_on A)).exists_isMinOn
    ⟨(uniform A ha,uniform A ha),hu,hu⟩ (score_cont Z).continuousOn
  exact ⟨z.1,z.2,hz.1,hz.2,fun P Q hp hq => h (show (P,Q) ∈
    {p : Law G | U3Network.On A p} ×ˢ {p : Law G | U3Network.On A p} from ⟨hp,hq⟩)⟩

lemma Opt.step {A : Finset G} {X Y Z : Law G} (h : Opt A Z X Y) (Q S : Law G) :
    1000 * ((X.conv Q).dif (Y.conv S)).H - 501*((X.conv Q).H+(Y.conv S).H) ≤
      1000 * ((Q.dif S).conv (Z.dif Z)).H - 501*(Q.H+S.H) := by
  have hl : score Z (X,Y) ≤ (X.link Q.opp).avg (fun z => (Y.link S.opp).avg
      (fun w => score Z (X.posterior Q.opp z,Y.posterior S.opp w))) := by
    apply Law.le_avg
    intro z hz
    apply Law.le_avg
    intro w hw
    exact h.2.2 _ _ (h.1.posterior hz) (h.2.1.posterior hw)
  have hf := fresh_entropy X Q.opp Y S.opp (Z.dif Z)
  have hq := X.posterior_entropy Q.opp
  have hs := Y.posterior_entropy S.opp
  have hh : Q.opp.dif S.opp = (Q.dif S).opp := by rw [Law.dif,Law.dif,Law.opp_conv]
  have h₁ : ((Q.dif S).opp.conv (Z.dif Z)).H = ((Q.dif S).conv (Z.dif Z)).H := by
    rw [← H_opp ((Q.dif S).conv _),opp_conv,opp_dif Z Z]
  rw [link_sum,link_sum] at hl
  rw [link_sum,link_sum,hh,h₁,show (X.conv Q).opp.dif (Y.conv S).opp =
    ((X.conv Q).dif (Y.conv S)).opp by simp only [Law.dif,Law.opp_conv],H_opp] at hf
  rw [link_sum,H_opp,Law.dif,opp_opp] at hq hs
  simp only [score,avg_sub,avg_smul,avg_add,avg_const] at hl
  linarith only [hl,hf,hq,hs]

#print axioms Opt.step
end Fresh
end Cyclic.Orders.NearFour.Exact
end
