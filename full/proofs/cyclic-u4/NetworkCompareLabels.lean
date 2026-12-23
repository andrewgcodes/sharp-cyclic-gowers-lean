import NetworkCompareCount

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

def Available (K : ℝ) (B : H → H → V) (F : Finset (H → V)) :=
  ∀ a b, ∃ p ∈ F, Match K B p a b

lemma three_density (hk : 2 ≤ K) (hS : size H / K ≤ num S) : 1/K^3 ≤ pr (Three S) := by
  have hK : 0 < K := by linarith
  rw [Cube.le_pr,triple_size]
  unfold Three
  rw [num_prod S (fun z : H × H => S z.1 ∧ S z.2),num_prod]
  have h := pow_le_pow_left₀ (div_nonneg (size_nonneg H) hK.le) hS 3
  rw [div_pow] at h
  rw [one_div,inv_mul_eq_div]
  linarith

omit [AddCommGroup V] [AddCommGroup H] [Fintype H] in
lemma four_size (hk : 2 ≤ K) (hF : len F ≤ K) :
    len (F ×ˢ (F ×ˢ (F ×ˢ F))) ≤ K^4 := by
  rw [Cube.len_prod,Cube.len_prod,Cube.len_prod,show K^4 = K * (K * (K*K)) by ring]
  have h := Cube.len_nonneg F
  have h' : 0 ≤ K := by linarith
  gcongr

omit [AddCommGroup V] [AddCommGroup H] [Fintype H] in
lemma three_size (hk : 2 ≤ K) (hF : len F ≤ K) :
    len (F ×ˢ (F ×ˢ F)) ≤ K^3 := by
  rw [Cube.len_prod,Cube.len_prod,show K^3 = K * (K*K) by ring]
  have h := Cube.len_nonneg F
  have h' : 0 ≤ K := by linarith
  gcongr

lemma fix_frame (hk : 2 ≤ K) (hF : len F ≤ K) (ha : Available K B F)
    (hS : size H / K ≤ num S) :
    ∃ p q r s, 1/K^7 ≤ pr (Frame K B S p q r s) := by
  let P := fun i : (H → V) × (H → V) × (H → V) × (H → V) =>
    Frame K B S i.1 i.2.1 i.2.2.1 i.2.2.2
  have h : 1/K^3 ≤ pr (fun t => ∃ i ∈ F ×ˢ (F ×ˢ (F ×ˢ F)), P i t) := by
    apply (three_density hk hS).trans
    apply Cube.pr_mono
    intro t ht
    obtain ⟨p,hp,h₁⟩ := ha t.1 t.2.1
    obtain ⟨q,hq,h₂⟩ := ha t.1 t.2.2
    obtain ⟨r,hr,h₃⟩ := ha t.2.1 t.2.2
    obtain ⟨s,hs,h₄⟩ := ha (t.1 + t.2.1) t.2.2
    exact ⟨(p,q,r,s),by simp only [mem_product,hp,hq,hr,hs,and_self],ht,h₁,h₂,h₃,h₄⟩
  have hK : 0 < K := by linarith
  obtain ⟨⟨p,q,r,s⟩,_,h⟩ := Cube.pr_claim _ P (by positivity) (four_size hk hF) (by positivity) h
  rw [← pow_add] at h
  exact ⟨p,q,r,s,h⟩

theorem fix_shifts (hk : 2 ≤ K) (hF : len F ≤ K) (ha : Available K B F)
    (u : H × H) (hE : 1/K^15 ≤ pr E) :
    ∃ p q r, 1/K^18 ≤ pr (fun t => E t ∧ Shifts K B u p q r t) := by
  let P := fun (i : (H → V) × (H → V) × (H → V)) t =>
    E t ∧ Shifts K B u i.1 i.2.1 i.2.2 t
  have h : 1/K^15 ≤ pr (fun t => ∃ i ∈ F ×ˢ (F ×ˢ F), P i t) := by
    apply hE.trans
    apply Cube.pr_mono
    intro t ht
    obtain ⟨p,hp,h₁⟩ := ha t.1 u.1
    obtain ⟨q,hq,h₂⟩ := ha t.2.1 u.2
    obtain ⟨r,hr,h₃⟩ := ha t.2.2 (-(u.1+u.2))
    exact ⟨(p,q,r),by simp only [mem_product,hp,hq,hr,and_self],ht,h₁,h₂,h₃⟩
  have hK : 0 < K := by linarith
  obtain ⟨⟨p,q,r⟩,_,h⟩ := Cube.pr_claim _ P (by positivity) (three_size hk hF) (by positivity) h
  rw [← pow_add] at h
  exact ⟨p,q,r,h⟩

#print axioms fix_frame
#print axioms fix_shifts

end Compare
end Cyclic.Network
end
