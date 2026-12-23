import OrdersCoupledPack

/-! Translates of the coefficient patch are disjoint
for a separated family. The packing argument is entirely in
the coefficient lattice. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}

section
open NearFour.Anchor (box mem_box card_box)
open Smoothed (patch mem_patch)
variable {k M : ℕ} {v : Fin k → G}

lemma translate {X Y : Z k} (hx : X ∈ patch π H v M) (hy : Y ∈ patch π H v M)
    {a b : Z k} (he : a+X = b+Y) :
    Close π (H+H) (read v a - read v b) := by
  have h₁ : read v X = Denom.Exact.ev v X := read_apply ..
  have h₂ : read v Y = Denom.Exact.ev v Y := read_apply ..
  have hxy := Rectify.sub (mem_patch.mp hy).2 (mem_patch.mp hx).2
  have e : read v a + read v X = read v b + read v Y := by rw [← map_add,he,map_add]
  rw [← h₁,← h₂] at hxy
  rwa [sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm ..))]

theorem disjoint_count (h : Separate π u K (H+H)) (hu : ∀ i, u i ∈ sums K (seed v))
    (hm : m ≤ K^3) (hK : K^5 ≤ M) :
    (K+1)^m * (patch π H v M).card ≤ (2*(M+M)+1)^k := by
  obtain ⟨f,hf⟩ := packed hu hm hK
  let D := patch π H v M
  let g : (Fin m → Fin (K+1)) × ↥D → ↥(box k (M+M)) := fun z =>
    ⟨f z.1 + z.2.val,mem_box.mpr fun i =>
      (Int.natAbs_add_le ..).trans (Nat.add_le_add (mem_box.mp (hf z.1).1 i)
        ((mem_patch.mp z.2.property).1 i))⟩
  have hi : Function.Injective g := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have e : f a+x.val = f b+y.val := congrArg Subtype.val he
    have hx := translate (π:=π) (H:=H) (v:=v) (M:=M) x.property y.property e
    rw [(hf a).2,(hf b).2] at hx
    have := h a b hx
    subst b
    exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
  have ht := Fintype.card_le_of_injective g hi
  simpa only [D,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_fin,card_box] using ht

#print axioms disjoint_count
end

/-! The cost of the extra factor in the translated
coefficient radius is at most three bits per original generator.
A maximal family at the wider scale therefore has much smaller
rank. -/
section
open Smoothed (patch)
variable {R j k M : ℕ} {v : Fin k → G}

lemma rank_bound (h : Separate π u K (H+H)) (hu : ∀ i, u i ∈ sums K (seed v))
    (hm : m ≤ K^3) (hK : K^5 ≤ M) (hp : 2 ≤ K)
    (hd : M^k ≤ 2^(3*j)*(patch π H v M).card)
    (hR : 2^(3*j+3*k) ≤ K^R) : m ≤ R := by
  have ht := disjoint_count h hu hm hK
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hK
  have he : K^m * M^k ≤ K^R * M^k := calc
    _ ≤ (K+1)^m * (2^(3*j)*(patch π H v M).card) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hd
    _ = 2^(3*j) * ((K+1)^m * (patch π H v M).card) := by ring
    _ ≤ 2^(3*j)*(2*(M+M)+1)^k := Nat.mul_le_mul_left _ ht
    _ ≤ 2^(3*j)*(2^3*M)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(3*j+3*k)*M^k := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ hR
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < K)).mp
    (Nat.le_of_mul_le_mul_right he (by positivity))

theorem frame (hK : K^5 ≤ M) (hp : 2 ≤ K) (hr : R+1 ≤ K^3)
    (hd : M^k ≤ 2^(3*j)*(patch π H v M).card)
    (hR : 2^(3*j+3*k) ≤ K^R) :
    ∃ m ≤ R, ∃ u : Fin m → G, (∀ i, u i ∈ sums K (seed v)) ∧
      ∀ x ∈ sums K (seed v), Represents π u K (H+H) x := by
  let F := fun m => ∃ u : Fin m → G, (∀ i, u i ∈ sums K (seed v)) ∧ Separate π u K (H+H)
  let T := (range (R+1)).filter F
  have hm : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Fin.elim0,
    fun i => Fin.elim0 i, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨m,hmem,hmax⟩ := exists_max_image T id hm
  obtain ⟨hh,u,hu,hf⟩ := mem_filter.mp hmem
  have hle := Nat.le_of_lt_succ (mem_range.mp hh)
  refine ⟨m,hle,u,hu,?_⟩
  intro x hx
  refine maximal hf ?_
  intro h
  have ha : ∀ i, (Fin.cons x u : Fin (m+1) → G) i ∈ sums K (seed v) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hu i
  have hlt := rank_bound h ha (by omega) hK hp hd hR
  exact Nat.not_succ_le_self m (hmax (m+1) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),_,ha,h⟩))

#print axioms rank_bound
#print axioms frame
end

end Cyclic.Orders.Joint.Coupled
end
