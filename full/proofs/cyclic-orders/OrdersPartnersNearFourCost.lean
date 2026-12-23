import OrdersPartnersNearFourSide

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

lemma Close.unc {p r : Law G} (h : Close p r q)
    (hq : 1 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) : p.H ≤ r.H + 2/q := by
  have hh := h.map ((fun x => x) ⊗ᵥ (fun _ => ()))
  simpa only [cond_unit,ent_id] using Close.cond_le _ _ _ _ hh hq hg

lemma regular_cost (p : Law ω) (N : Law G) {Q R : ω → Law G} (h : RegularSide q Q R)
    (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) :
    N.cost (p.bind Q) ≤ 2*N.cost (p.bind R) + N.cost N + 2/q := by
  let w := p.bind fun i => (R i).prod (Q i)
  let D : G × G → G := fun z => z.1 - z.2
  have hx : w.map Prod.fst = p.bind R := by apply avg_ext; intro f; simp [w]
  have hy : w.map Prod.snd = p.bind Q := by apply avg_ext; intro f; simp [w]
  have hh : Close ((w.map D).conv N) ((p.bind R).conv N) q := by
    intro f hf
    simp only [avg_conv,avg_map,w,D,avg_bind,avg_prod,← avg_sub]
    apply bounded_avg
    intro i
    simp only [avg_sub]
    rw [avg_swap (R i) (Q i)]
    have hl := h i (fun _ s => N.avg fun a => f (s+a)) (fun _ _ => bounded_avg fun _ => hf _)
    simpa only [avg_const] using hl
  have hc : N.cost (w.map D) ≤ N.cost (p.bind R) + 2/q := by
    rw [cost,cost,conv_comm N,conv_comm N]
    linarith only [hh.unc (by linarith) hg]
  have ht := w.mask N N Prod.fst (fun z => - D z)
  rw [Law.map_neg,opp_opp,show (fun z : G × G => z.1 + -D z) = Prod.snd by
    funext z; unfold D; abel,hx,hy] at ht
  linarith only [ht,hc]

lemma kH_mix (p : Law ω) (T : ω → τ) (N : Law G) (R : ω → Law G) :
    p.kH T (test R N) - N.H =
      (p.map T).avg fun t => N.cost ((p.post T t).bind R) := by
  rw [kH_chain]
  conv_lhs => rhs; rw [← (p.map T).avg_const N.H]
  rw [← avg_sub]
  apply avg_congr
  intro i _
  rw [cost,conv_comm]
  apply congrArg (· - N.H)
  apply congrArg Law.H
  apply avg_ext
  intro f
  simp [test]

lemma kI_estimate (p : Law ω) (T : ω → τ) (N : Law G) {S : ω → G}
    {Q R : ω → Law G} (h : RegularSide q Q R) (hs : Sim p T S R)
    (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) :
    p.kI T (test Q N) ≤ 2*p.info N S T + N.cost N + 2/q := by
  have ht : p.kI T (test Q N) ≤ p.kH T (test Q N) - N.H :=
    sub_le_sub_left (p.le_avg fun i _ => by
      rw [test,conv_comm]
      exact sub_nonneg.mp (N.cost_nonneg _)) _
  rw [kH_mix] at ht
  rw [sim_info _ _ _ _ hs,kH_mix]
  refine ht.trans ?_
  have h' := (p.map T).avg_mono (fun t _ => regular_cost (p.post T t) N h hq hg)
  simpa only [avg_add,avg_const,avg_smul] using h'

lemma cost_self (N Z : Law G) (hz : Z.opp = Z) : N.cost N ≤ 4*N.rd Z := by
  have he : Z.rd N.opp = N.rd Z := by
    rw [rd,rd,dif,opp_opp,H_opp,dif,hz,conv_comm,add_comm Z.H]
  linarith only [N.comparison Z N,Z.cost_le_twice_rd N,he]

lemma err_symm (p : Law ω) (Z : Law G) (hz : Z.opp = Z) (S Sp : ω → G) :
    p.err Z Sp S = p.err Z S Sp := by
  have hh := cost_opp Z (p.map fun i => S i - Sp i)
  rw [hz,← Law.map_neg] at hh
  simpa only [neg_sub] using! hh

#print axioms kI_estimate

end Cyclic.Orders.NearFour.Kernel
end
