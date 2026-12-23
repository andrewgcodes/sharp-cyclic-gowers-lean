import OrdersMomentsExpression
import OrdersMomentsHomogeneous
import OrdersShortAgreement

/-! Propagate a fixed discrepancy from its frequent pattern. The probes
are the individual argument coordinates, including the base. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row)
open Sharp (eps)
variable {e n d L M B : ℕ} {I J H : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [AddCommGroup H] {F : Fin d → H → ℝ} {U D K : Finset (H → ℝ)}
  {p : J → I → ℤ} {u : J → Row d}

def probe (H : Type) [AddCommGroup H] (i : I) : (I → H) →+ H where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

def probes (I H : Type) [Fintype I] [AddCommGroup H] : Finset ((I → H) →+ H) :=
  univ.image (probe H)

def coords (x : I → H) := ∅ ∪ args (probes I H) x
omit [DecidableEq I] in
lemma coord_mem (x : I → H) (i : I) : x i ∈ coords x :=
  mem_union_right _ (mem_image.mpr ⟨probe H i,mem_image_of_mem _ (mem_univ _),rfl⟩)

omit [DecidableEq I] in
lemma image_inputs (q : Params (e+1) (I → H)) (w : Word (e+1)) (i : I) :
    Span (inputs (probes I H) ∅ q) (1+(e+1)) (slot w q i) := by
  let S := inputs (probes I H) ∅ q
  have hx : q.2 i ∈ S := mem_union_left _ (coord_mem _ _)
  have ht (j) : q.1 j i ∈ S := mem_union_right _ (mem_biUnion.mpr
    ⟨j,mem_univ _,mem_image.mpr ⟨probe H i,mem_image_of_mem _ (mem_univ _),rfl⟩⟩)
  rw [Moments.slot_eq,Pi.add_apply,Finset.sum_apply]
  exact (Span.atom hx).add ((Span.sum (s := w) (fun j _ => Span.atom (ht j))).mono
    (by simpa using card_le_univ w))

lemma high_equation (hb : Bounded p u n L) (hc : Controls e B M U D)
    (hf : ∀ j, F j ∈ U) (hB : n*(1+(e+1)) ≤ 2^B)
    (q : Params (e+1) (I → H)) :
    N (e-1) (Fintype.card J+(d+(L+M))) D (inputs (probes I H) ∅ q)
      (alt (fun w => expression p u F (slot w q))) :=
  expr_high hb hc hf (AddMonoidHom.id _) q fun j w =>
    (span_lin (hb.1 j) (image_inputs q w)).mono hB

lemma test_inputs (h : Fin e → H) (t : Fin e → I) (x : H) (w : Word e)
    (z : H) (hz : z ∈ coords (slot w (inject t h,0))) : Span (points (h,x)) e z := by
  obtain ⟨φ,hφ,rfl⟩ := mem_image.mp ((mem_union.mp hz).resolve_left (notMem_empty _))
  obtain ⟨i,_,rfl⟩ := mem_image.mp hφ
  exact inject_bound t h w i x

lemma test_difference {n' : ℕ} (he : e ≤ 2^M)
    (hdec : ∀ {S Y : Finset H}, (∀ y ∈ Y, Span S (2^M) y) →
      ∀ {z}, N (e-1) M D Y z → N (e-1) n' K S z)
    (hp : ∀ x, N (e-1) M D (coords x) (expression p u F x))
    (h : Fin e → H) (t : Fin e → I) (x : H) :
    N (e-1) (e+n') K (points (h,x)) (Propagate.delta (expression p u F) (inject t h) 0) :=
  Propagate.signed_sum (fun w => hdec (fun z hz => (test_inputs h t x w z hz).mono he)
    (hp (slot w (inject t h,0))))

def Tame (e B : ℕ) (F : Fin d → H → ℝ) (D : Finset (H → ℝ)) (w : Row d) :=
  ∀ c : Params e H, Good (e-1) B D (pairFn w F) c

lemma test_to_row {n' : ℕ} (hb : Bounded p u n L) (hc : Controls e B M U D)
    (hf : ∀ j, F j ∈ U) (hn : 1 ≤ n) (hB : (e+1)*n ≤ 2^B)
    (hB' : (e+1)*(e+1) ≤ 2^B) (t : Fin e → I)
    (hp : ∀ h : Fin e → H, ∀ x, N (e-1) n' K (points (h,x))
      (Propagate.delta (expression p u F) (inject t h) 0)) :
    Tame e (n' + (Fintype.card J + (d + (L + (extensionSize n e + M)))) +
      (d + (Fintype.card J + n^e + L + M)) + 2) F (D ∪ K) (series p u t) := by
  rintro ⟨h,x⟩
  let c : Params e H := (h,x)
  let w := series p u t
  let r := Fintype.card J + n^e + L
  have h₁ := test_gap hb hc hf hn hB (S := points c)
    (h := h) (fun j => Span.atom (mem_points_step c j)) t
  have h₂ (j) : N (e-1) (r+M) D (points c)
      ((w j : ℝ) * (pol (F j) h - Propagate.delta (F j) h x)) := by
    have hv : (w j).natAbs ≤ 2^r := by
      unfold r
      rw [pow_add,pow_add,mul_assoc]
      exact (hb.series_le t j).trans (Nat.mul_le_mul (Propagate.le_two _)
        (Nat.mul_le_mul_right _ (Propagate.le_two _)))
    apply (missing_base hc (hf j) c hB').zsmul
    simpa using (Nat.cast_le (α := ℤ)).mpr hv
  have h₃ := N.sum (s := univ) (m := d) (by simpa using Propagate.le_two d)
    (fun j _ => h₂ j)
  have hx : N (e-1) (d+(r+M)) D (points c)
      (pol (pairFn w F) h - Propagate.delta (pairFn w F) h x) := by
    have hlin (y) : Propagate.delta (pairFn w F) h y =
        ∑ j, (w j : ℝ) * Propagate.delta (F j) h y := by
      simp only [Propagate.delta,alt,pairFn,pair,zsmul_eq_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [pol,hlin,← sum_sub_distrib,← mul_sub]
    exact h₃
  let m := n' + (Fintype.card J + (d + (L + (extensionSize n e + M)))) + (d+(r+M))
  have ha := (hp h x).weaken le_rfl (show n' ≤ m by unfold m; omega)
    (subset_union_right (s₁ := D)) (Subset.refl _)
  have hh := ha.sub (h₁.weaken le_rfl (show _ ≤ m by unfold m; omega)
    subset_union_left (Subset.refl _))
  rw [sub_sub_cancel] at hh
  have hfinal := hh.sub (hx.weaken le_rfl (show _ ≤ m+1 by unfold m;omega)
    subset_union_left (Subset.refl _))
  rw [sub_sub_cancel] at hfinal
  exact hfinal

end Reduce
#print axioms Reduce.test_to_row
end Cyclic.Orders.Agreement
end
