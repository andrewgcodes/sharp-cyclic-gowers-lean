import PartnersStripSizes
import DenomSeven

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [Fintype G] {V : Type} [AddCommGroup V]
  {a b d k l m n p : ℕ} {f g : G → ℝ} {B U : G → G → ℝ}
  {F R : Finset (G → ℝ)} {D : Finset ℝ} {T : G → Finset ℝ}
  {P : Fin d → G → ℝ} {ω : G → G → Fin d → ℤ} {ψ : G → Fin d → ℚ}


def ε : ℝ := 1/2^20

lemma tiny : ε ≤ 1/1000000 := by norm_num [ε]

lemma rare_union {I J : Type} [Fintype I] [Nonempty I] {S : Finset J}
    (hs : Few n S) (P : J → I → Prop) (h : ∀ v ∈ S, pr (P v) ≤ 1/2^(n+20)) :
    pr (fun x => ∃ v ∈ S, P v x) ≤ ε := by
  apply (Denom.pr_finset S P).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 1/2^(n+20))).trans_eq ?_
  rw [pow_add,ε]
  field_simp

def pool (n : ℕ) (F : Finset (G → ℝ)) :=
  (F.filter (fun f => Few (n+(n+20+n)) (values f))).biUnion values

omit [AddCommGroup G] in
lemma pool_bound (hf : Few n F) : Few (n+(n+(n+20+n))) (pool n F) :=
  (hf.sub (filter_subset _ _)).biUnion (fun _ h => (mem_filter.mp h).2)

/-- If the chosen function is frequent then its whole image is small.
The union used for evaluating it elsewhere is independent of the pair. -/
theorem rare_choice (hf : Few n F) (hd : ∀ f ∈ F, LowDefect n f) (hc : Few n D)
    (U : G → G → ℝ) (hu : ∀ x, U x ∈ F) (h : ∀ x, U x x ∈ D) :
    pr (fun x => ¬ ∀ y, U x y ∈ pool n F) ≤ ε := by
  let P := fun f x => U x = f ∧ ¬ ∀ y, f y ∈ pool n F
  have hpr (f) (hF : f ∈ F) : pr (P f) ≤ 1/2^(n+20) := by
    by_contra! hh
    have h₀ : 0 < pr (P f) := lt_trans (by positivity) hh
    obtain ⟨x,_,hx⟩ := pr_exists h₀
    have ha : 1/((2:ℝ)^(n+20)) ≤ pr (fun x => ∃ v ∈ D, f x = v) :=
      hh.le.trans (pr_mono (fun i hi => ⟨U i i,h i,congrFun hi.1.symm i⟩))
    obtain ⟨v,_,hv⟩ := pr_claim D (fun v i => f i = v) (by positivity) hc (by positivity) ha
    have hsize : Few (n+(n+20+n)) (values f) := by
      rw [Few,pow_add _ n (n+20+n),pow_add _ (n+20) n]
      exact (atom_size f (by positivity) hv).trans (mul_le_mul_of_nonneg_right
        (hd f hF) (by positivity))
    exact hx (fun y => mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hF,hsize⟩,value_mem f y⟩)
  exact (pr_mono fun x he => ⟨U x,hu x,rfl,he⟩).trans (rare_union hf P hpr)

theorem choose_base (bad : G → G → G → Prop)
    (h : ∀ a b, pr (bad a b) ≤ ε) :
    ∃ t, pr (fun z : G × G => bad z.2 (z.1-t) t) ≤ ε := by
  have hp : pr (fun z : (G × G) × G => bad z.1.2 z.1.1 z.2) ≤ ε := by
    rw [pr_pair (fun z : G × G => bad z.2 z.1)]
    exact Law.avg_of_le _ (fun i _ => h _ _)
  rw [pr_pair_rev (fun z : G × G => bad z.2 z.1)] at hp
  obtain ⟨t,_,ht⟩ := exists_min_image univ
    (fun x => pr (fun z : G × G => bad z.2 z.1 x)) univ_nonempty
  refine ⟨t,?_⟩
  let e : G × G ≃ G × G := Equiv.prodCongr (Equiv.subRight t) (Equiv.refl G)
  rw [show pr (fun z : G × G => bad z.2 (z.1-t) t) = _
    from pr_equiv e (fun z : G × G => bad z.2 z.1 t)]
  exact (Law.le_avg _ (fun x _ => ht _ (mem_univ x))).trans hp

#print axioms rare_choice
#print axioms choose_base

end Cyclic.Partners.Strip
end
