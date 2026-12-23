import OrdersPartnersNearFourBudget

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

/-- The kernels are mixtures over the same hidden law. Only the
second mixture has a shift, retained on the underlying finite space. -/
def Core (μ : Law ι) (U : ι → Law G) (Z : Law G) (j d a : ℝ) : Prop :=
  ∃ (Ω T : Type) (_ : Fintype Ω) (_ : Fintype T)
    (p : Law Ω) (E : Ω → ι) (t : Ω → T) (S Sp Y : Ω → G),
    Sim p t S (U ∘ E) ∧ Sim p t Sp (fun i => shift (U (E i)) (Y i)) ∧ p.dominated E μ ∧
    p.CMI S Sp t ≤ j ∧ p.CKL E t μ ≤ d ∧ p.err Z S Sp ≤ a

lemma shift_zero (V : Law G) : shift V 0 = V := by apply avg_ext; intro f; simp

omit [AddCommGroup G] in
lemma sim_unit (p : Law ω) (X : ω → G) (E : ω → ι) (r : Law ι)
    (U : ι → Law G) (he : p.map E = r) (hx : p.map X = r.bind U) :
    Sim p (fun _ => ()) X (U ∘ E) := by
  apply avg_ext
  intro f
  have h := congrArg (fun l => l.avg fun x => f (x,())) hx
  rw [← he] at h
  simpa only [avg_map,avg_bind,Function.comp_apply,avg_experiment,pair] using h

theorem start (r : Law ι) (U : ι → Law G)
    (N Z : Law G) (hz : Z.opp = Z) :
    Core r U Z (N.cost (r.bind U)) 0
      (Z.cost N + (Z.cost N + N.rd N)) := by
  let μ := r.bind U
  let O := fun i : G × G => i.1 + i.2
  let P := (μ.prod N).twin O
  let X : (G × G) × (G × G) → G := Prod.fst ∘ Prod.fst
  let Y : (G × G) × (G × G) → G := Prod.fst ∘ Prod.snd
  let q := P.prod r
  refine ⟨((G × G) × (G × G)) × ι,Unit,inferInstance,inferInstance,q,Prod.snd,
    fun _ => (),X ∘ Prod.fst,Y ∘ Prod.fst,fun _ => 0,?_,?_,?_,?_,?_,?_⟩
  · apply sim_unit q _ _ r U (P.prod_snd r)
    change (P.prod r).map _ = _
    rw [prod_old]
    change P.map (Prod.fst ∘ Prod.fst) = μ
    rw [Law.map_comp]
    dsimp only [P,twin]
    rw [extend_fst,prod_fst]
  · simp only [shift_zero]
    apply sim_unit q _ _ r U (P.prod_snd r)
    change (P.prod r).map _ = _
    rw [prod_old]
    change ((μ.prod N).twin O).map (Prod.fst ∘ Prod.snd) = μ
    rw [Law.map_comp,twin_draw,prod_fst]
  · exact fun _ hi => by
      have h := q.mass_map_pos Prod.snd hi
      rw [show q.map Prod.snd = r from P.prod_snd r] at h
      exact h
  · rw [← CMI_map q Prod.fst X Y (fun _ => ()),show q.map Prod.fst = P from P.prod_fst r, CMI_unit]
    exact ((μ.prod N).twin_information Prod.fst O).trans_eq (cost_mi μ N)
  · exact le_of_eq (by simpa only [q,prod_snd] using q.CKL_unit Prod.snd)
  · change Z.cost ((P.prod r).map ((fun i => X i - Y i) ∘ Prod.fst)) ≤ _
    rw [prod_old]
    exact twin_noise μ N Z hz


variable {μ : Law ι} {U : ι → Law G} {Z : Law G} {j d a : ℝ}

theorem Core.mono (hf : Core μ U Z j d a) {j' d' a' : ℝ}
    (hj : j ≤ j') (hd : d ≤ d') (ha : a ≤ a') : Core μ U Z j' d' a' := by
  obtain ⟨Ω,T,_,_,p,E,t,S,Sp,Y,h,hp,he,h1,h2,h3⟩ := hf
  exact ⟨Ω,T,inferInstance,inferInstance,p,E,t,S,Sp,Y,h,hp,he,h1.trans hj,h2.trans hd,h3.trans ha⟩

theorem Core.mixture (hf : Core μ U Z j d a) :
    ∃ w : Law ι, w.dominated id μ ∧ w.KL μ ≤ d ∧ w.avg (fun i => Z.cost (U i)) ≤ j+a := by
  obtain ⟨ω,τ,_,_,p,E,T,S,Sp,_,h,_,he,hj,hd,ha⟩ := hf
  refine ⟨p.map E,?_,?_,?_⟩
  · exact p.dominated_joint E μ (p.map E) (fun i => i) (map_id _).symm he
  · apply le_trans _ hd
    rw [KL,avg_map,CKL_expand]
    exact sub_le_sub_left (p.cond_le E T) _
  · rw [avg_map]
    exact (sim_cost p T _ Z h).trans
      ((p.info_coupled Z S Sp T).trans (add_le_add hj ha))

def sym (V : Law G) := V.dif V

lemma sym_conv (V W : Law G) :
    (sym V).dif (sym W) = sym (V.conv W) := by
  rw [sym,sym,sym,Law.dif,opp_dif,Law.dif,Law.dif,Law.dif,opp_conv,conv_cross]

lemma sym_pow (V : Law G) (n : ℕ) :
    sym (convPow V n) = convPow (sym V) n := by
  induction n with
  | zero => simp [sym,dif,show (pure (0:G)).opp = pure 0 by apply avg_ext; intro f; simp]
  | succ n ih =>
    rw [convPow_succ,← sym_conv,ih,convPow_succ,Law.dif,show (sym V).opp = sym V from V.opp_dif V]

#print axioms start
#print axioms Core.mixture

end Cyclic.Orders.NearFour.Kernel
end
