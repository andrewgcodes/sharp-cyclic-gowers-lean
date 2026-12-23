import SharpPartnersExpansion
import SharpCoordSynth

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false
variable {p d n : ℕ} [NeZero p] {S : Finset (Z d)} {c : Poly d}
  {A B : Endo p d} {T : Z d →+ Z d}

abbrev Labels (S : Finset (Z d)) (T : Z d →+ Z d) := ↥(S.image T)

def block (S : Finset (Z d)) (T : Z d →+ Z d) (u : Z d) :=
  S.filter (fun k => T k = u)

def coeff (p : ℕ) [NeZero p] (S : Finset (Z d)) (c : Poly d) (T : Z d →+ Z d)
    (i : Labels S T) := synth p (block S T i.val) c

def characters (p : ℕ) [NeZero p] (S : Finset (Z d)) (T : Z d →+ Z d)
    (i : Labels S T) : Grid p d → ℂ := phase i.val

omit [NeZero p] in
lemma honest_diff (h : honest p ((diff (diff S)).image T)) : honest p (diff (S.image T)) := by
  intro u hu hr
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact h _ (mem_image.mpr ⟨_,sub_mem_sub (sub_mem_sub ha hb) (sub_mem_sub ha ha),
    by rw [sub_self,sub_zero,map_sub]⟩) hr

omit [NeZero p] in
lemma honest_quad (h : honest p ((diff (diff S)).image T)) :
    honest p (diff (diff (S.image T))) := by
  intro u hu hr
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp hx
  obtain ⟨k,hk,l,hl,rfl⟩ := mem_sub.mp hy
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
  obtain ⟨k,hk',rfl⟩ := mem_image.mp hk
  obtain ⟨l,hl',rfl⟩ := mem_image.mp hl
  exact h _ (mem_image.mpr ⟨_,sub_mem_sub (sub_mem_sub hi' hj') (sub_mem_sub hk' hl'),
    by simp only [map_sub]⟩) hr

theorem orthogonal (h : honest p ((diff (diff S)).image T)) :
    Orthogonal Subtype.val (characters p S T) := by
  intro i j k l
  have he : i.val - j.val - (k.val - l.val) ∈ diff (diff (S.image T)) :=
    sub_mem_sub (sub_mem_sub i.property j.property) (sub_mem_sub k.property l.property)
  have h₁ : balanced Subtype.val i j k l ↔ i.val-j.val-(k.val-l.val) = 0 := by
    rw [balanced,show i.val-j.val-(k.val-l.val)=i.val-j.val-k.val+l.val by abel]
  simp only [characters,corner,← phase_sub_left,phase_expect_of_mem (honest_quad h) he,h₁]

theorem decomposition (S : Finset (Z d)) (c : Poly d)
    (ht : ∀ k x, phase k (A (B x)) = phase (T k) x)
    (h : honest p ((diff (diff S)).image T)) :
    Representation (A.comp B) (synth p S c) (coeff p S c T) (characters p S T) where
  expand x t := by
    have hm : ∀ i ∈ S, T i ∈ S.image T := fun _ hi => mem_image_of_mem _ hi
    have h₀ : synth p S c (x+A (B t)) =
        ∑ i ∈ S, (c i * phase i x) * phase (T i) t := by
      simp only [synth,phase_add,ht,mul_assoc]
    rw [AddMonoidHom.comp_apply,h₀,regroup _ _ _ hm]
    exact (sum_coe_sort (S.image T) (fun i => synth p (block S T i) c x * phase i t)).symm
  unit i := phase_zero _
  mul i x y := phase_add _ _ _
  pair i j := by
    have hh := phase_orthogonal (honest_diff h) i.property j.property
    simp only [Subtype.val_inj] at hh
    by_cases e : i = j
    · rw [if_pos e]; rwa [if_pos e] at hh
    · rw [if_neg e]; rwa [if_neg e] at hh

#print axioms orthogonal
#print axioms decomposition

end Cyclic.Sharp.Partners
end
