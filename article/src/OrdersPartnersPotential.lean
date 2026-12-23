import OrdersPartnersKL

noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω B C : Type} [Fintype Ω] [Fintype B] [Fintype C]
variable {μ ν : Law Ω}
variable {I J : Type} [Fintype I] [Fintype J]
variable (F : I → Ω → B) (Z : J → Ω → C) (c a : ℝ)

namespace Variation

def cost (μ ν : Law Ω) :=
  c * μ.KL ν - (∑ i, divAt μ ν (F i)) + a * ∑ j, divAt μ ν (Z j)

lemma KL_continuous {X : Type} [TopologicalSpace X] (P : X → Law Ω) (q : Law Ω)
    (h : ∀ i, Continuous (fun x => (P x).mass i)) :
    Continuous (fun x => (P x).KL q) :=
  (continuous_finsetSum _ (fun i _ => (h i).mul continuous_const)).sub (Law.H_comp P h)

lemma divAt_continuous (f : Ω → B) (q : Law Ω) :
    Continuous (fun μ => divAt μ q f) := by
  refine KL_continuous (fun μ : Law Ω => μ.map f) (q.map f) ?_
  intro y
  simp only [Law.mass_map]
  apply continuous_finsetSum
  intro i _
  by_cases hi : f i = y
  · simp only [if_pos hi]
    exact Law.mass_cont i
  · simp only [if_neg hi]
    exact continuous_const

lemma cost_continuous (q : Law Ω) :
    Continuous (fun μ => cost F Z c a μ q) := by
  have h : Continuous (fun μ : Law Ω => μ.KL q) :=
    KL_continuous id q Law.mass_cont
  exact ((continuous_const.mul h).sub
    (continuous_finsetSum _ fun i _ => divAt_continuous (F i) q)).add
    (continuous_const.mul (continuous_finsetSum _ fun j _ => divAt_continuous (Z j) q))

lemma supported_compact (E : Ω → Prop) : IsCompact {ν : Law Ω | Supported ν E} := by
  have he : {ν : Law Ω | Supported ν E} = ⋂ x : Ω, ⋂ (_ : ¬ E x), {ν | ν.mass x ≤ 0} := by
    ext ν
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Supported]
    exact ⟨fun h x hx => le_of_not_gt fun hy => hx (h x hy),
      fun h x hx => Classical.byContradiction fun hn => hx.not_ge (h x hn)⟩
  rw [he]
  apply Law.lawCompact.of_isClosed_subset _ (Set.subset_univ _)
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (Law.mass_cont x) continuous_const

end Variation

variable [Nonempty Ω]

def potential (ν : Law Ω) :=
  c * ν.KL (Law.unif Ω) - (∑ i, divAt ν (Law.unif Ω) (F i)) +
    a * ∑ j, divAt ν (Law.unif Ω) (Z j)

theorem potential_min (E : Ω → Prop) (hE : 0 < Cube.pr E) :
    ∃ ν : Law Ω, Supported ν E ∧
      ∀ ρ : Law Ω, Supported ρ E → potential F Z c a ν ≤ potential F Z c a ρ := by
  have he : Set.Nonempty {ν : Law Ω | Supported ν E} :=
    ⟨(Law.unif Ω).given E,fun _ hx => ((Law.unif Ω).given_support E hE hx).1⟩
  obtain ⟨ν,hν,hm⟩ := (Variation.supported_compact E).exists_isMinOn he
    (Variation.cost_continuous F Z c a (Law.unif Ω)).continuousOn
  exact ⟨ν,hν,fun _ h => hm h⟩

#print axioms potential_min

end Cyclic.Orders
end
