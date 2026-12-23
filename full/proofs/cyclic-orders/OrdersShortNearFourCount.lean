import OrdersShortNearFourMin

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Width
open Matrix
open scoped Matrix
variable {r : ℕ} {A B : Mat r}

/-- Weighted fibre counting without rounding a bound on each fibre. -/
lemma count {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) {P Q : ℕ}
    (h : ∀ y, Fintype.card {x // f x = y} * P ≤ Q) :
    Fintype.card X * P ≤ Fintype.card Y * Q := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma,sum_mul]
  simpa using sum_le_sum (s := univ) (fun y _ => h y)

def Wide {X : Type} (A : Mat r) (f : X → Z r) (N : ℕ) :=
  ∀ x y, height (A *ᵥ (f x-f y)) < N

lemma parity {X : Type} [Nonempty X] {N : ℕ} {f : X → Z r}
    (hw : Wide A f N) :
    ∃ (t : X → Fin (finrank ℤ (smallSpan A N)) → Fin 2) (q : X → Z r),
      ∀ x y, t x = t y → f x-f y = (2:ℤ) • (q x-q y) := by
  let L := smallSpan A N
  let e := (Module.finBasis ℤ L).equivFun
  let o := Classical.arbitrary X
  let z : X → L := fun x => ⟨f x-f o,Submodule.subset_span (hw x o)⟩
  let t := fun x i => (⟨(e (z x) i % 2).toNat,by omega⟩ : Fin 2)
  let u := fun x => e.symm (fun i => e (z x) i / 2)
  refine ⟨t,fun x => (u x).val,?_⟩
  intro x y hxy
  have h : z x - z y = (2:ℤ) • (u x - u y) := by
    apply e.injective
    rw [map_smul,map_sub,map_sub]
    funext i
    simp only [u,LinearEquiv.apply_symm_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have he := congrArg Fin.val (congrFun hxy i)
    dsimp [t] at he
    omega
  have h' := congrArg L.subtype h
  rw [map_sub,map_smul,map_sub] at h'
  change (f x-f o)-(f y-f o) = _ at h'
  rwa [sub_sub_sub_cancel_right] at h'

def factor (w N : ℕ) := if w < N then w else 2*N
def portion (A B : Mat r) (N : ℕ) := ∏ i, factor (weight A (B.col i)) N

lemma grow (A B : Mat r) (N : ℕ) :
    2^(active A B (N*2)).card * portion A B (N*2) ≤ 2^r * portion A B N := by
  have he : 2^(active A B (N*2)).card =
      ∏ i, if weight A (B.col i) < N*2 then 2 else (1:ℕ) := by
    rw [← prod_filter,prod_const];rfl
  have hr : 2^r = ∏ _i : Fin r, (2:ℕ) := by simp
  rw [he,hr,portion,portion,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod'
  intro i _
  unfold factor
  split_ifs <;> omega

theorem packing (hA : A.det ≠ 0) (h : Greedy A B) (n : ℕ)
    {X : Type} [Fintype X] (f : X → Z r) (hf : Function.Injective f)
    (hbox : Wide A f (2^n)) :
    Fintype.card X * portion A B (2^n) ≤ 2^r * (2^n)^r := by
  induction n generalizing X with
  | zero =>
    have hs : Subsingleton X := ⟨fun x y => hf (sub_eq_zero.mp
      (mulVec_injective_of_det_ne_zero hA ((small (hbox x y)).trans
        (mulVec_zero _).symm)))⟩
    have hh : portion A B 1 = 2^r := by
      simp [portion,factor,weight]
    rw [pow_zero,hh,one_pow,mul_one]
    exact mul_le_of_le_one_left (Nat.zero_le _) (Fintype.card_le_one_iff_subsingleton.mpr hs)
  | succ n ih =>
    cases isEmpty_or_nonempty X with
    | inl hx => simp
    | inr hx =>
      obtain ⟨t,q,he⟩ := parity hbox
      have half (i) : Fintype.card {x // t x = i} * portion A B (2^n) ≤ 2^r * (2^n)^r := by
        let Y := {x // t x = i}
        have hq (x y : Y) := he x.val y.val (x.property.trans y.property.symm)
        apply ih (fun x : Y => q x.val)
        · intro x y hxy
          apply Subtype.ext
          apply hf
          exact sub_eq_zero.mp (by rw [hq x y,show q x.val = q y.val from hxy,sub_self,smul_zero])
        intro x y
        apply height_lt (by positivity)
        intro j
        have ht := (le_height _ j).trans_lt (hbox x.val y.val)
        rw [hq x y,mulVec_smul,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul] at ht
        have ht := ht.trans_eq (pow_succ 2 n)
        exact (show ((A *ᵥ (q x.val-q y.val)) j).natAbs < 2^n by
          rw [show (2:ℤ).natAbs = 2 from rfl] at ht;omega)
      have hc := count t half
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
      have hle := h.rank (show 1 < (2:ℕ)^(n+1) by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := n);omega)
      have hd := hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle))
      rw [pow_succ] at hd ⊢
      have hpos : 0 < portion A B (2^n) :=
        prod_pos fun i _ => by unfold factor weight;split <;> positivity
      apply le_of_mul_le_mul_left _ hpos
      calc
        _ = (Fintype.card X * portion A B (2^n)) * portion A B (2^n*2) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right (portion A B (2^n*2)) hd
        _ = (2^(active A B (2^n*2)).card * portion A B (2^n*2)) * (2^r*(2^n)^r) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (grow A B (2^n))
        _ = _ := by rw [mul_pow];ring

#print axioms packing
end Width
end Cyclic.Orders.NearFour
end
