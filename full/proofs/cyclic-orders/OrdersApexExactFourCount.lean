import OrdersApexExactFourPivot

/-! A vector in the test span is determined by its entries away
from the completing coordinates. Count the permitted integer values
in those entries. The bound is independent of the pivot heights. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Pivot
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {d m n A t : ℕ} {a : Fin m → Fin d} {T : Finset (Fin d → ℤ)}

lemma inj_coord (h : LinearIndependent ℝ (fun j => (space T).mkQ (axis (a j)))) :
    Function.Injective a := by
  intro i j he
  apply h.injective
  simp only [he]

lemma supported {u : Vec d} (ha : Function.Injective a)
    (hz : ∀ i, i ∉ Set.range a → u i = 0) :
    (∑ j, u (a j) • axis (a j)) = u := by
  funext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hi
    rw [sum_eq_single j]
    · simp [axis]
    · intro k _ hne
      simp [axis,(ha.ne hne).symm]
    simp
  rw [hz i hi]
  apply sum_eq_zero
  intro j _
  have hne : i ≠ a j := fun e => hi ⟨j,e.symm⟩
  simp [axis,hne]

lemma determined (h : LinearIndependent ℝ (fun j => (space T).mkQ (axis (a j))))
    {u : Vec d} (hu : u ∈ space T) (hz : ∀ i, i ∉ Set.range a → u i = 0) : u = 0 := by
  have he := supported (inj_coord h) hz
  have hk : (space T).mkQ (∑ j, u (a j) • axis (a j)) = 0 := by
    rw [he]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hu
  simp only [map_sum,map_smul] at hk
  have hv := Fintype.linearIndependent_iff.mp h (fun j => u (a j)) hk
  simpa only [hv,zero_smul,sum_const_zero] using he.symm

def code (n : ℕ) (z : ℤ) (hz : z.natAbs ≤ 2^(n+1)) : Fin (2^(n+3)) :=
  ⟨(z+(2^(n+1):ℕ)).toNat,by
    rw [show n+3=n+1+2 by omega,pow_add 2 (n+1) 2]
    have hpos : 0 < 2^(n+1) := by positivity
    omega⟩

lemma code_inj (x y : ℤ) (hx : x.natAbs ≤ 2^(n+1)) (hy : y.natAbs ≤ 2^(n+1))
    (h : code n x hx = code n y hy) : x = y := by
  have he := congrArg Fin.val h
  change (x+(2^(n+1):ℕ)).toNat = (y+(2^(n+1):ℕ)).toNat at he
  omega

theorem volume (h : LinearIndependent ℝ (fun j => (space T).mkQ (axis (a j))))
    (ht : ∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(n+1)) :
    T.card ≤ 2^((n+3)*(d-m)) := by
  let I := {i : Fin d // i ∉ Set.range a}
  have hI : Fintype.card I = d-m := by
    unfold I
    rw [
      Fintype.card_subtype_compl (fun i => i ∈ Set.range a),
      Set.card_range_of_injective (inj_coord h),Fintype.card_fin,Fintype.card_fin]
  let f (v : T) (i : I) := code n (v.val i) (ht _ v.property _)
  have hi : Function.Injective f := by
    intro u v he
    have hm := (space T).sub_mem (mem u.property) (mem v.property)
    have hz : row u.val - row v.val = 0 := by
      apply determined h hm
      intro i hi
      have hh := code_inj _ _ (ht _ u.property i) (ht _ v.property i)
        (congrFun he (⟨i,hi⟩ : I))
      simp only [Pi.sub_apply,row,hh,sub_self]
    apply Subtype.ext
    funext i
    exact Int.cast_injective (α := ℝ) (congrFun (sub_eq_zero.mp hz) i)
  have he := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,hI,← pow_mul] at he

theorem count (h : LinearIndependent ℝ (fun j => (space T).mkQ (axis (a j))))
    (hm : m ≤ d) (ht : 2 ≤ t) (hd : d ≤ A*t^9)
    (hsize : 2^(t^9*d) ≤ 2^(A*t^17)*T.card)
    (hb : ∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(t^9+1)) :
    m ≤ 4*A*t^8 := by
  have hpow := hsize.trans (Nat.mul_le_mul_left _ (volume h hb))
  rw [← pow_add] at hpow
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hr := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 9 ≤ 17)
  have hbound := hd.trans (Nat.mul_le_mul_left A hr)
  have hi : t^9*m ≤ 4*(A*t^17) := by
    rw [Nat.mul_sub,add_mul] at he
    have h1 := Nat.mul_le_mul_left (t^9+3) hm
    rw [add_mul,add_mul] at h1
    rw [add_mul (t^9) 3 m] at he
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^9)
  exact hi.trans_eq (by ring)

#print axioms determined
#print axioms volume
#print axioms count
end Cyclic.Orders.NearFour.Exact.Pivot
end
