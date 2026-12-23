import PartnersStripUniform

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


def frequent (T : G → Finset ℝ) (m : ℕ) : Finset ℝ :=
  (univ.biUnion T).filter fun v => 1/2^(m+20) ≤ pr (fun a => v ∈ T a)

omit [AddCommGroup G] in
lemma total_freq [Nonempty G] (ht : ∀ a, Few m (T a)) (S : Finset ℝ) :
    ∑ v ∈ S, pr (fun a => v ∈ T a) ≤ (2:ℝ)^m := by
  simp only [pr_num,num_sum,← sum_div]
  rw [sum_comm,div_le_iff₀ (size_pos G)]
  calc
    _ ≤ ∑ _ : G, (2:ℝ)^m := by
      apply sum_le_sum
      intro a _
      rw [@sum_boole ℝ ℝ _ (fun v => v ∈ T a) (fun _ => Classical.propDecidable _) S]
      apply le_trans _ (ht a)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro v hv
      exact ((@mem_filter ℝ (fun v => v ∈ T a) (fun _ => Classical.propDecidable _) S v).mp hv).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl

lemma frequent_size (ht : ∀ a, Few m (T a)) : Few (m+(m+20)) (frequent T m) := by
  have h := (sum_le_sum (s := frequent T m) (fun v hv => (mem_filter.mp hv).2)).trans
    (total_freq ht (frequent T m))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  rw [Few,pow_add]
  exact h

lemma rare_intersection (ht : ∀ a, Few m (T a)) :
    pr (fun z : Box G => ∃ v ∈ T z.2.1, v ∈ T z.2.2.1 ∧ v ∉ frequent T m) ≤ ε := by
  let bad := fun a b => ∃ v ∈ T a, v ∈ T b ∧ v ∉ frequent T m
  have h (a) : pr (bad a) ≤ ε := by
    apply rare_union (ht a) (fun v b => v ∈ T b ∧ v ∉ frequent T m)
    intro v hv
    by_contra! hh
    have h' := hh.le.trans (pr_mono (Q := fun b => v ∈ T b) (fun _ h => h.1))
    obtain ⟨b,_,hb⟩ := pr_exists (lt_trans (by positivity : (0:ℝ) < 1/2^(m+20)) hh)
    exact hb (mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_univ _,hv⟩,h'⟩)
  change pr (fun z : Box G => bad z.2.1 z.2.2.1) ≤ ε
  rw [pr_pair (fun (_ : G) (u : Trip G) => bad u.1 u.2.1),Law.avg_const]
  rw [pr_pair (fun a (u : G × G) => bad a u.1)]
  exact Law.avg_of_le _ (fun a _ => (pr_pad (bad a) G).le.trans (h a))

theorem global_alphabet (ht : ∀ a, Few m (T a))
    (h : pr (fun z : Box G => delta f z ∉ T z.2.1) ≤ 4*ε) :
    ∃ S : Finset ℝ, Few (m+(m+20)) S ∧ pr (fun z => delta f z ∉ S) ≤ 9*ε := by
  refine ⟨frequent T m,frequent_size ht,?_⟩
  have h₁ := second_failure f T h
  have h₂ := rare_intersection ht
  apply le_trans _ (((union_bound _ _).trans
    (add_le_add ((union_bound _ _).trans (add_le_add h h₁)) h₂)).trans_eq
      (show 4*ε+4*ε+ε=9*ε by ring))
  apply pr_mono
  intro z hz
  by_cases ha : delta f z ∈ T z.2.1
  · by_cases hb : delta f z ∈ T z.2.2.1
    · exact Or.inr ⟨_,ha,hb,hz⟩
    · exact Or.inl (Or.inr hb)
  · exact Or.inl (Or.inl ha)

def completedBits (m : ℕ) := (m+(m+20)+1)*(32000+32000)

attribute [local irreducible] vocab in
theorem complete (ht : ∀ a, Few m (T a))
    (h : pr (fun z : Box G => delta f z ∉ T z.2.1) ≤ 4*ε) :
    ∃ g : G → ℝ, pr (fun z => f z ≠ g z) ≤ 1/100 ∧
      Few (completedBits m) (values (delta g)) := by
  obtain ⟨S,hs,he⟩ := global_alphabet ht h
  obtain ⟨g,hg,hg'⟩ := fixed_completion f S (9*ε) (by norm_num [ε]) he
  refine ⟨g,hg.trans (by norm_num [ε]),Few.values_of (f := delta g) (S := vocab S 32000) ?_ hg'⟩
  have h₁ : len S+1 ≤ (2:ℝ)^(m+(m+20)+1) := by
    rw [pow_succ,mul_two]
    exact add_le_add hs (one_le_pow₀ (by norm_num))
  apply (len_vocab S 32000).trans
  rw [completedBits,pow_mul]
  exact pow_le_pow_left₀ (by linarith [len_nonneg S]) h₁ _

#print axioms global_alphabet
#print axioms complete

end Cyclic.Partners.Strip
end
