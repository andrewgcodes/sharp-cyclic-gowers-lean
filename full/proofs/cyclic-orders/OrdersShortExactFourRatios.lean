import OrdersShortExactFourMeans

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

lemma Flag.to_last {z : ℝ} (h : Flag Λ P (s++[z]))
    {d q : ℕ} (hd : s.length+1 ≤ d) (hq : s.length+1 ≤ 2^q) :
    ∀ x ∈ s++[z], x ≤ ((scale d)^2)^q*z := by
  induction q generalizing Λ P s with
  | zero =>
    rw [pow_zero] at hq
    rw [List.eq_nil_of_length_eq_zero (by omega : s.length = 0)]
    simp
  | succ q ih =>
    let n := (s.length+1)/2
    have hn : n ≤ s.length := by unfold n;omega
    have he : ∃ u v : List ℝ, s=u++v ∧ u.length ≤ v.length+1 ∧ v.length+1 ≤ 2^q := by
      refine ⟨s.take n,s.drop n,(List.take_append_drop ..).symm,?_⟩
      rw [List.length_take,List.length_drop,min_eq_left hn]
      unfold n
      rw [pow_succ] at hq
      omega
    obtain ⟨u,v,rfl,hu,hv⟩ := he
    rw [List.append_assoc] at h ⊢
    obtain ⟨U,V,_,hV,_⟩ := h.split
    have hp := hV.positive z (by simp)
    have h1 := scale_one d
    have hV' := ih hV (by rw [List.length_append] at hd;omega) hv
    rw [pow_succ',mul_assoc]
    apply h.maximum d _ _ _ (by positivity) hV'
    · simpa [Nat.add_assoc] using hd
    · simp
    · simpa using hu

theorem Flag.ratios (h : Flag Λ P s) {d q : ℕ} (hd : s.length ≤ d)
    (hq : s.length ≤ 2^q) : Ratios s (((scale d)^2)^q) := by
  induction s generalizing Λ P with
  | nil => exact List.Pairwise.nil
  | cons x s ih =>
    have hh : Flag Λ P ([x]++s) := h
    obtain ⟨U,V,_,hV,_⟩ := hh.split
    rw [List.length_cons] at hd hq
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hV (by omega) (by omega)⟩
    intro y hy
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
    have he : Flag Λ P (((x::u)++[y])++v) := by simpa using h
    obtain ⟨U',V',h',_,_⟩ := he.split
    rw [List.length_append,List.length_cons] at hd hq
    exact h'.to_last (d := d) (q := q) (by simp;omega) (by simp;omega) x (by simp)

namespace Block

variable (a : Block Λ P ι)

lemma independent : LinearIndependent ℝ a.b := by
  apply Fintype.linearIndependent_iff.mpr
  intro v hv i
  have h := congrArg (a.c i) hv
  simpa [map_sum,map_smul,a.dual] using h

lemma hull_eq (h : ∀ x ∈ Λ, P x = 0) :
    hull Λ = Submodule.span ℝ (Set.range a.b) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have he := a.recov x hx
    rw [h x hx,sub_zero] at he
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (a.mem i)

lemma synth (h : ∀ x ∈ Λ, P x = 0) (x : E) (hx : x ∈ hull Λ) :
    x = ∑ i, a.c i x • a.b i := by
  unfold hull at hx
  induction hx using Submodule.span_induction with
  | mem x hx => simpa only [h x hx,sub_zero] using a.recov x hx
  | zero => simp
  | add x y _ _ ih ig =>
    simp only [map_add,add_smul,sum_add_distrib]
    exact congrArg₂ (· + ·) ih ig
  | smul c x _ ih =>
    simp only [map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum]
    exact congrArg (c • ·) ih

end Block

def loss (d q : ℕ) : ℝ := (((d:ℝ)+1)^q)^2 * ((scale d)^2)^q

theorem euclidean {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {d q : ℕ} {L : Submodule ℤ V} (hL : LocallyFinite L)
    (hd : finrank ℝ (hull L) = d) (hq : d ≤ 2^q) :
    ∃ (β : Fin d → V) (c : Fin d → V →ₗ[ℝ] ℝ),
      (∀ i, β i ∈ L) ∧ (∀ x ∈ L, ∀ i, ∃ m : ℤ, c i x = (m:ℝ)) ∧
      (∀ x ∈ hull L, x = ∑ i, c i x • β i) ∧
      (∀ i x, |c i x| * ‖β i‖ ≤ loss d q * ‖x‖) ∧
      (∀ i j, c i (β j) = if i = j then 1 else 0) := by
  obtain ⟨P,s,h,he⟩ := complete_flag hL
  have hs : s.length = d := by
    obtain ⟨ι,_,a,ha⟩ := h.some_block
    rw [a.hull_eq he,finrank_span_eq_card a.independent,ha] at hd
    exact hd
  obtain ⟨ι,_,a,hb⟩ := h.divide (h.ratios hs.le (hs.le.trans hq))
    (one_le_pow₀ (one_le_pow₀ (scale_one _))) d hs.le (hs.le.trans hq)
  let e := (Fintype.equivFinOfCardEq (hb.card.trans hs)).symm
  refine ⟨a.b ∘ e,fun i => a.c (e i),fun i => a.mem _,fun x hx i =>
    a.integer _ _ hx (he x hx),?_,fun i => hb.prod _,?_⟩
  · intro x hx
    exact (a.synth he x hx).trans (e.sum_comp (fun i => a.c i x • a.b i)).symm
  · intro i j
    simp [a.dual]

#print axioms euclidean
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
