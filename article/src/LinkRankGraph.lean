import ShortRank
import ShortRankPartitionDefs
import CoordRank

/-!
# Projecting the integral coefficients in a mixed representation

Only relations forced by equality of labels are imposed. Each such
relation is short and its image is controlled on the original list.
-/
noncomputable section
namespace Cyclic.RankGraph
open Finset Counting Cube Denom.Exact Matrix
open scoped Pointwise Classical
set_option autoImplicit false
variable {H V α : Type} [AddCommGroup H] [AddCommGroup V] {d k b : ℕ}

lemma ev_difference (Z : Fin d → V) (z w : Fin d → ℤ) :
    ev Z (z-w) = ev Z z - ev Z w := by
  simp only [ev,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

lemma small_difference {z w : Fin d → ℤ}
    (hz : ∀ i, (z i).natAbs ≤ 2^b) (hw : ∀ i, (w i).natAbs ≤ 2^b) (i : Fin d) :
    ((z-w) i).natAbs ≤ 2^(b+1) := by
  rw [Pi.sub_apply,sub_eq_add_neg,pow_succ,mul_two]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz i) (by simpa using hw i))

lemma relation (P : Fin k → V) (Z : Fin d → V) (f : H → V) (z : H → Fin d → ℤ)
    (S : H → Prop) (φ : H × H → α)
    (hs : ∀ x, S x → RBox b P (f x - ev Z (z x)))
    (he : ∀ x y u v, S x → S y → S u → S v → φ (x,y) = φ (u,v) →
      x-y = u-v ∧ RBox b P (f x-f y-(f u-f v)))
    {x y u v : H} (hx : S x) (hy : S y) (hu : S u) (hv : S v)
    (h : φ (x,y) = φ (u,v)) :
    RBox (5*b+4) P (ev Z (z x-z y-(z u-z v))) := by
  have ha := (((((he _ _ _ _ hx hy hu hv h).2.add (hs x hx).neg).add (hs y hy)).add
    (hs u hu)).add (hs v hv).neg)
  rw [show b+b+1+b+1+b+1+b+1 = 5*b+4 by omega] at ha
  simp only [ev_difference]
  convert ha using 1
  abel

lemma projection {n : ℕ} (hn : 5*b+4 ≤ n) (P : Fin k → V) (Z : Fin d → V)
    (f : H → V) (z : H → Fin d → ℤ) (S : H → Prop) (φ : H × H → α)
    (hz : ∀ x i, (z x i).natAbs ≤ 2^b)
    (hs : ∀ x, S x → RBox b P (f x - ev Z (z x)))
    (he : ∀ x y u v, S x → S y → S u → S v → φ (x,y) = φ (u,v) →
      x-y = u-v ∧ RBox b P (f x-f y-(f u-f v))) :
    ∃ (ι : Type) (A : ι → Fin d → ℤ) (p : Short.Pivot A (2^n)),
      (∀ i, RBox n P (ev Z (A i))) ∧
      ∀ x y u v, S x → S y → S u → S v → φ (x,y) = φ (u,v) →
        (x,p.proj *ᵥ z x) - (y,p.proj *ᵥ z y) = (u,p.proj *ᵥ z u) - (v,p.proj *ᵥ z v) := by
  let ι := {a : Fin d → ℤ // (∀ i, (a i).natAbs ≤ 2^n) ∧ RBox n P (ev Z a)}
  let A := fun i : ι => i.val
  obtain ⟨p⟩ := Short.exists_pivot A (fun i => i.property.1)
  refine ⟨ι,A,p,fun i => i.property.2,?_⟩
  intro x y u v hx hy hu hv h
  apply Prod.ext (he _ _ _ _ hx hy hu hv h).1
  have ha (i) : ((z x-z y-(z u-z v)) i).natAbs ≤ 2^n :=
    (small_difference (small_difference (hz x) (hz y)) (small_difference (hz u) (hz v)) i).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hb := (relation P Z f z S φ hs he hx hy hu hv h).mono hn
  have hh : p.proj *ᵥ (z x-z y-(z u-z v)) = 0 := p.proj_kills ⟨_,ha,hb⟩
  simp only [mulVec_sub] at hh
  exact sub_eq_zero.mp hh

variable [Fintype H] [Fintype α] [DecidableEq H]

def graph (S : H → Prop) (u : H → Fin d → ℤ) :=
  (univ.filter S).image (fun x => (x,u x))

omit [AddCommGroup H] in
lemma graph_len (S : H → Prop) (u : H → Fin d → ℤ) :
    len (graph S u) = num S := by
  unfold graph len num
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

omit [AddCommGroup H] in
lemma graph_mem {S : H → Prop} {u : H → Fin d → ℤ} {w : H × (Fin d → ℤ)}
    (h : w ∈ graph S u) : S w.1 ∧ u w.1 = w.2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨(mem_filter.mp hx).2,rfl⟩

lemma graph_bound (S : H → Prop) (w : H → Fin d → ℤ) (φ : H × H → α)
    (h : ∀ x y u v, S x → S y → S u → S v → φ (x,y) = φ (u,v) →
      (x,w x) - (y,w y) = (u,w u) - (v,w v)) :
    len (graph S w - graph S w) ≤ size α := by
  let A := graph S w
  have ex (t) (ht : t ∈ A-A) : ∃ x y, S x ∧ S y ∧ (x,w x) - (y,w y) = t := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact ⟨x,y,(mem_filter.mp hx).2,(mem_filter.mp hy).2,rfl⟩
  choose! x y hx hy ht using ex
  let g := fun t => φ (x t,y t)
  rw [size,← card_univ]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
  intro t ht' r hr' e
  exact (ht _ ht').symm.trans ((h _ _ _ _ (hx _ ht') (hy _ ht') (hx _ hr') (hy _ hr') e).trans
    (ht _ hr'))

#print axioms projection
#print axioms graph_bound
end Cyclic.RankGraph
