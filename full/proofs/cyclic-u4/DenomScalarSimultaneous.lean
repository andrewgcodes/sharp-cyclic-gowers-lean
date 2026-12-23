import DenomScalarCover

/-! A simultaneous family of rational models on a popular set of the
original successful cubes. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}

variable {H : Type} [AddCommGroup H] [Fintype H] {K : ℝ} {C : ℕ}

def familyLoss (C : ℕ) := 12+countLoss C*8

theorem popular_tuples {X : Type} [Fintype X] [Nonempty X]
    {Y : Type} (A : X → Prop) (L : Idx → Finset Y) (P : Idx → Y → X → Prop)
    (hk : 2 ≤ K) (ha : 1/K^11 ≤ pr A)
    (hl : ∀ i, len (L i) ≤ K^b)
    (hm : ∀ i, pr (fun x => A x ∧ ¬∃ y ∈ L i, P i y x) ≤ 2/K^16) :
    ∃ f : Idx → Y, 1/K^(12+b*8) ≤ pr (fun x => A x ∧ ∀ i, P i (f i) x) := by
  have hp : 0 < K := by linarith
  have hbad : pr (fun x => A x ∧ ¬∀ i, ∃ y ∈ L i, P i y x) ≤ 8*(2/K^16) := by
    rw [← idx_size]
    apply le_trans _ (pr_union_bound hm)
    apply pr_mono
    rintro x ⟨hx,hh⟩
    obtain ⟨i,hi⟩ := not_forall.mp hh
    exact ⟨i,hx,hi⟩
  have hh : 1/K^12 ≤ 1/K^11-8*(2/K^16) := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hk 4
    field_simp
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K^4)]
  have he := hh.trans (pr_subtract ha hbad)
  have hT : len (Fintype.piFinset L) ≤ K^(b*8) := by
    rw [len,Fintype.card_piFinset,Nat.cast_prod]
    apply (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hl i)).trans_eq
    rw [prod_const,card_univ,show Fintype.card Idx = 8 by decide,pow_mul]
  let R := fun (f : Idx → Y) (x : X) => A x ∧ ∀ i, P i (f i) x
  have hc : ∀ x, (A x ∧ ∀ i, ∃ y ∈ L i, P i y x) → ∃ f ∈ Fintype.piFinset L, R f x := by
    rintro x ⟨hx,hp⟩
    choose f hf hy using hp
    exact ⟨f,Fintype.mem_piFinset.mpr hf,hx,hy⟩
  obtain ⟨f,_,hf⟩ := frequent R hk hT he hc
  exact ⟨f,hf⟩

theorem simultaneous (hex : IntegerExact C) {S : Finset V}
    (q : H → V) (A : H → Prop) (ha : ∀ x, A x → q x ∈ S) (hs : S.card ≤ 2^n)
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    {φ : Character V} {P : Fin d → V} (hc : Detects φ S P n (rank C n)) (v : ℤ)
    (E : Box H → Prop) (he : 1/K^11 ≤ pr E)
    (hu : ∀ u, E u → internal A u ∧ delta (obs φ q n d (rank C n)) u = v) :
    ∃ W : Idx → Fin (d+rank C n) → V, 1/K^(familyLoss C) ≤ pr (fun u =>
      E u ∧ ∀ i, RBox (modelBits n d (rank C n)) (W i) (q (vertex i u))) := by
  choose Y hy ht using fun i => cover_rich hex q A ha hs hn hk hkn hc (carry i v)
  let f := obs φ q n d (rank C n)
  let hit := fun i (W : Fin (d+rank C n) → V) u => RBox (modelBits n d (rank C n)) W (q (vertex i u))
  apply popular_tuples E Y hit hk he hy
  intro i
  let B := fun x => (A x ∧ rich f (carry i v) K x) ∧
    ∀ W ∈ Y i, ¬ RBox (modelBits n d (rank C n)) W (q x)
  have h₁ : pr (fun u => B (vertex i u)) ≤ 1/K^16 := by
    rw [pr_vertex]
    exact ht i
  have h₂ := rare_at f v hk i
  have h₃ := (union_bound _ _).trans (add_le_add h₂ h₁)
  rw [show (1:ℝ)/K^16+1/K^16 = 2/K^16 by ring] at h₃
  apply le_trans _ h₃
  apply pr_mono
  rintro u ⟨hE,hmiss⟩
  obtain ⟨hu',hv⟩ := hu u hE
  by_cases h : rich f (carry i v) K (vertex i u)
  · exact Or.inr ⟨⟨hu' i,h⟩,fun W hw hx => hmiss ⟨W,hw,hx⟩⟩
  · exact Or.inl ⟨hv,h⟩

#print axioms popular_tuples
#print axioms simultaneous

def boxed (A : H → Prop) (q : H → V) (n : ℕ) (P : Fin d → V) (u : Box H) :=
  internal A u ∧ IBox n P (delta q u)

theorem fixed_event [Module ℚ V] {S : Finset V} (hs : S.card ≤ 2^n)
    (A : H → Prop) (q : H → V) (P : Fin d → V)
    (hk : 2 ≤ K) (he : size H^4/K ≤ num (boxed A q n P)) (r : ℕ) :
    ∃ (φ : Character V) (v : ℤ), Detects φ S P n r ∧
      1/K^11 ≤ pr (fun u => boxed A q n P u ∧ delta (obs φ q n d r) u = v) := by
  obtain ⟨φ,hφ,hc⟩ := scaled_observation hs P (r^5) (r+1)
  let m := scaleBits n d (r^5) (r+1)
  let F := fun v u => boxed A q n P u ∧ delta (obs φ q n d r) u = v
  have h₁ : len (carries (period m)) ≤ K^10 :=
    (carries_len _).trans (pow_le_pow_left₀ (by norm_num) hk _)
  have h₂ : 1/K^1 ≤ pr (boxed A q n P) := by
    rw [pow_one,popular,box_size]
    exact he
  have h₃ (u) (hu : boxed A q n P u) : ∃ v ∈ carries (period m), F v u := by
    have hd : d ≤ m := by unfold m scaleBits; omega
    have hn : n ≤ m := by unfold m scaleBits; omega
    exact ⟨_,carry_mem (fun i => q (vertex i u)) (period_pos m)
      (error_small hd hn hφ hu.2),hu,rfl⟩
  obtain ⟨v,_,hv⟩ := frequent F hk h₁ h₂ h₃
  exact ⟨φ,v,hc,hv⟩

theorem joint_box [Module ℚ V] (hex : IntegerExact C)
    (A : H → Prop) (q : H → V) (P : Fin d → V) (hn : 2 ≤ n)
    (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hs : Cyclic.symbols A q ≤ 2^n)
    (he : size H^4/K ≤ num (boxed A q n P)) :
    ∃ W : Fin (8*(d+rank C n)) → V, 1/K^(familyLoss C) ≤ pr (fun u =>
      boxed A q n P u ∧ ∀ i, RBox (modelBits n d (rank C n)) W (q (vertex i u))) := by
  let S := (univ.filter A).image q
  have hS : S.card ≤ 2^n := hs
  have ha : ∀ x, A x → q x ∈ S := fun x hx =>
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  obtain ⟨φ,v,hc,hφ⟩ := fixed_event hS A q P hk he (rank C n)
  obtain ⟨U,hu⟩ := simultaneous hex q A ha hS hn hk hkn hc v _ hφ (fun _ h => ⟨h.1.1,h.2⟩)
  let e : Idx ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  let W := fun i => U (e.symm i)
  refine ⟨Exact.flatten W,hu.trans (pr_mono ?_)⟩
  intro u h
  refine ⟨h.1.1,fun i => ?_⟩
  apply RBox.flatten (P := W) (e i)
  simpa only [W,Equiv.symm_apply_apply] using h.2 i

#print axioms fixed_event
#print axioms joint_box

end Cyclic.Denom.Scalar
end
