import PartnersRankDefs
import ShortIndividual

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false

def MixedAt (a c : ℕ) : Prop :=
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    {n L b k : ℕ} {K : ℝ}, 2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L →
    b ≤ n → k ≤ n → ∀ (A : H → Prop) (f g j : H → V)
    (E : H × H → Prop) (P : Fin k → V), len (values f) ≤ 2^n → 1/K^a ≤ pr E →
    (∀ x y, E (x,y) → A x ∧ RBox b P (f x + g y + j (0-x-y))) →
    ∃ (S : H → Prop) (r : ℕ) (Z : Fin r → V),
      (∀ x, S x → A x) ∧ size H/K^c ≤ num S ∧ r ≤ c*L ∧
      ∀ x, S x → ∃ v w, f x = v + w ∧ RBox (n^c) P v ∧ IBox (n^c) Z w


lemma mixed_at (h : Mixed) (a : ℕ) : ∃ c, MixedAt a c := h a

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {n L a b c d e k r m : ℕ} {K : ℝ}


open Short.Individual
variable {f : H → V}

lemma empty_box [Module ℚ V] {v : V} (h : RBox b (fun _ : Fin 0 => (0:V)) v) : v = 0 := by
  obtain ⟨D,z,hp,_,_,he⟩ := h
  simp only [ev,Finset.univ_eq_empty,Finset.sum_empty,← Nat.cast_smul_eq_nsmul ℚ] at he
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hp.ne')

lemma popular [Module ℚ V] (hm : MixedAt a c) (hn : 2 ≤ n) (hl : 1 ≤ L)
    (hln : L ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    (hd : len (defects f) ≤ K^a) (hf : len (values f) ≤ 2^n) :
    ∃ (S : Finset H) (r : ℕ) (U : Fin r → V), S.Nonempty ∧
      size H ≤ K^c * len S ∧ r ≤ c*L ∧ ∀ x ∈ S, IBox (n^c) U (f x) := by
  have hp : 0 < K := by linarith
  obtain ⟨v,hv⟩ := popular_defect f (by positivity) hd
  let E := fun z : H × H => defect f z.1 z.2 = v
  have he : 1/K^a ≤ pr E := by rw [le_pr,size_prod,← sq]; exact hv
  let j := fun x => -(f (-x) + v)
  let P := fun _ : Fin 0 => (0:V)
  have hz (x y : H) (h : E (x,y)) : True ∧ RBox 0 P (f x+f y+j (0-x-y)) := by
    have h' : f x + f y - f (x+y) = v := h
    unfold j
    rw [show -(0-x-y) = x+y by abel,← h',show f x+f y+ -(f (x+y) +
      (f x + f y - f (x+y))) = 0 by abel]
    exact ⟨trivial,RBox.zero _ _⟩
  obtain ⟨S,r,U,_,hs,hr,hu⟩ := hm hn hl hln hk hkl (Nat.zero_le n) (Nat.zero_le n)
    (fun _ => True) f f j E P hf he hz
  have hne : 0 < num S := (div_pos (size_pos H) (by positivity)).trans_le hs
  refine ⟨univ.filter S,r,U,card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hne),
    (div_le_iff₀' (by positivity)).mp hs,hr,?_⟩
  intro x hx
  obtain ⟨y,w,heq,hy,hw⟩ := hu _ (mem_filter.mp hx).2
  rwa [heq,empty_box hy,zero_add]

lemma tags (hk : 2 ≤ K) (hd : len (defects f) ≤ K^a)
    {F : Finset H} (hF : len F ≤ K^c) :
    len (F.image f + (defects f - defects f)) ≤ K^(c+(a+a)) := by
  have h₀ : 0 < K := by linarith
  rw [pow_add,pow_add]
  exact H6.sum_bound ((len_image _ _).trans hF) (H6.diff_bound hd hd)

lemma extend {S : Finset H} {U : Fin d → V} (hk : 2 ≤ K) (hd : len (defects f) ≤ K^a)
    (hs : S.Nonempty) (hS : size H ≤ K^c * len S) (hu : ∀ x ∈ S, IBox b U (f x)) :
    ∃ (z : H → Fin d → ℤ) (t : H → V), (∀ x i, (z x i).natAbs ≤ 2^(b+1)) ∧
      len (values t) ≤ K^(c+(a+a)) ∧ ∀ x, f x = ev U (z x) + t x := by
  have hcov : ((univ + S).card : ℝ) ≤ K^c * (S.card : ℝ) := (len_card _).trans hS
  obtain ⟨F,_,hF,h⟩ := ruzsa_covering_add hs hcov
  let D := F.image f + (defects f - defects f)
  have hh (x : H) : ∃ y ∈ D, IBox (b+1) U (f x-y) := by
    obtain ⟨w,hw,z,hz,hv'⟩ := mem_add.mp (h (mem_univ x))
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_sub.mp hz
    have he : x + v = w + u := by rw [← hv']; abel
    refine ⟨f w + (defect f x v - defect f w u),
      add_mem_add (mem_image_of_mem f hw) (sub_mem_sub (defect_mem _ _ _) (defect_mem _ _ _)),?_⟩
    convert (hu u hu').sub (hu v hv) using 1
    rw [defect,defect,he]
    abel
  choose t ht he using hh
  unfold IBox at he
  choose z hz hh using he
  refine ⟨z,t,hz,(len_mono ?_).trans (tags hk hd hF),fun x => sub_eq_iff_eq_add.mp (hh x)⟩
  exact image_subset_iff.mpr fun x _ => ht x

#print axioms popular
#print axioms extend

end Cyclic.Partners.Rank
end
