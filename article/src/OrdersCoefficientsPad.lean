import OrdersCoefficientsPrepare
import OrdersOrderedMetricBasic

/-! Pad only the slice coordinates, leaving the distinguished palette
input unchanged. No cost errors enter the padded coordinates. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered Short
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {m r t L n d k : ℕ} {A : Finset V} {P : Fin k → V} {B : Balls V}

namespace Pad
def embed (e : Fin d ↪ Fin L) (x : Fin d → ℚ) :=
  Function.extend e x (fun _ => 0)

def restrict (e : Fin d ↪ Fin L) : (Fin L → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  LinearMap.pi (fun i => LinearMap.proj (e i))

lemma read (e : Fin d ↪ Fin L) (x : Fin d → ℚ) : restrict e (embed e x) = x :=
  funext fun i => e.injective.extend_apply x (fun _ => 0) i

lemma size (e : Fin d ↪ Fin L) (x : Fin d → ℚ) (hx : SmallVec (2^L) x) :
    SmallVec (2^L) (embed e x) := by
  obtain ⟨q,z,hq,hd,hz,he⟩ := hx
  let g := Function.extend e z (fun _ => 0)
  refine ⟨q,g,hq,hd,?_,?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [show g (e i) = z i from e.injective.extend_apply _ _ _]
      exact hz i
    · simp only [g,Function.extend_apply' _ _ _ hj,Int.natAbs_zero,Nat.zero_le]
  · funext j
    rw [Pi.smul_apply,smul_eq_mul,Short.rat]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [show g (e i) = z i from e.injective.extend_apply _ _ _,
        show embed e x (e i) = x i from e.injective.extend_apply _ _ _]
      exact congrFun he i
    · simp only [g,embed,Function.extend_apply' _ _ _ hj,mul_zero,Int.cast_zero]

lemma cols (e : Fin d ↪ Fin L) {M : (Fin d → ℚ) →ₗ[ℚ] V} (hm : Columns L A M) :
    Columns L A (M.comp (restrict e)) := by
  intro j
  rw [LinearMap.comp_apply]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    have h : restrict e (Pi.single (e i) 1) = Pi.single i 1 := by
      funext t
      simp [restrict,Pi.single_apply,e.injective.eq_iff]
    rw [h]; exact hm i
  · have h : restrict e (Pi.single j 1) = 0 := by
      funext t
      exact Pi.single_eq_of_ne (show e t ≠ j from fun h => hj ⟨_,h⟩) _
    rw [h,map_zero]
    exact Uses.zero _ _

end Pad

lemma Model.pad {F : Tab m r H V} (h : Model m r n L B t A P F) :
    ∃ (T : Tab m r H (Fin L → ℚ)) (M : (Fin L → ℚ) →ₗ[ℚ] V),
      (∀ p x z, SmallVec (2^L) (T p x z)) ∧ Columns L A M ∧
      Err m r n (Thick B t (RBox L P)) (F - fun p x z => M (T p x z)) := by
  obtain ⟨d,T,M,hd,hT,hM,h⟩ := h
  let e := Fin.castLEEmb hd
  exact ⟨fun p x z => Pad.embed e (T p x z),M.comp (Pad.restrict e),
    fun p x z => Pad.size _ _ (hT.2.2 p x z),Pad.cols e hM,
    by simpa only [LinearMap.comp_apply,Pad.read]⟩

lemma Code.mono {T : Tab m r H (Fin d → ℚ)} {n' L' : ℕ} (h : Code m r n L T)
    (hn : n ≤ n') (hl : L ≤ L') : Code m r n' L' T :=
  ⟨h.1.mono hn,fun p => (h.2.1 p).mono hn hl,fun p x z => (h.2.2 p x z).bits_mono hl⟩

#print axioms Model.pad
end Cyclic.Orders.Coefficients
end
