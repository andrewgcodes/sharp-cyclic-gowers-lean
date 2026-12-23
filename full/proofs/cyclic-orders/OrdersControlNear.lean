import OrdersControlNearRank
import OrdersDenomNear
import OrdersShortNear
import OrdersDescentNear

/-!
# Near-sharp geometric conversion

The completion dimension is chosen before the entropy cost. For
every permitted law, one rank bound holds on all the slot supports.
The real exponent is the Boolean degree plus the prescribed slack.
-/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false

theorem geometric_large (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ d₀ : ℕ, k+1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ C₀ : ℕ, ∃ C : ℕ, 1 ≤ C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
        [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (ν : Law (Params d H)) (A : H → Prop) (q : H → V),
        Supported ν (full (k+1) A q) → ν.KL (Law.unif _) ≤ (C₀:ℝ)*n → Star ν slot →
          ∃ R : ℕ, (∀ i : Word d, On q (fun x => 0 < (ν.map (slot i)).mass x) (R+1)) ∧
            ((R+1:ℕ):ℝ) ≤ (C:ℝ)*(n:ℝ)^((k:ℝ)+ε) := by
  obtain ⟨d₀,hd₀,hdim⟩ := scalar_bounds_large k he
  refine ⟨d₀,hd₀,?_⟩
  intro d hd C₀
  obtain ⟨K,hK,hs⟩ := hdim d hd
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  let m := Fintype.card (Word d)
  obtain ⟨C,hC,hbound⟩ := threshold_exponent K (budget_pos hK' C₀ m)
    (show 0 ≤ (k:ℝ)+ε by positivity) m
  refine ⟨C,hC,?_⟩
  intro n hn H V _ _ _ _ ν A q hν hkl hstar
  obtain ⟨R,Z,hprobe,htrace,hlow,hrank⟩ := whiten_all ν A q hν
  have hz : Probes ν Z K ((k:ℝ)+ε) := by
    intro v hv
    exact hs (wide k d) ν slot (fun i x => ⟪v,Z i x⟫) hstar (hprobe v hv).le (hlow v)
  exact ⟨R,hrank,hbound hn (near_rank (hd₀.trans hd) hn hK' hkl htrace hlow hz)⟩

theorem geometric (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℕ, k+1 ≤ d ∧ ∀ C₀ : ℕ, ∃ C : ℕ, 1 ≤ C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
        [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (ν : Law (Params d H)) (A : H → Prop) (q : H → V),
        Supported ν (full (k+1) A q) → ν.KL (Law.unif _) ≤ (C₀:ℝ)*n → Star ν slot →
          ∀ i : Word d, ∃ R : ℕ, On q (fun x => 0 < (ν.map (slot i)).mass x) (R+1) ∧
            ((R+1:ℕ):ℝ) ≤ (C:ℝ)*(n:ℝ)^((k:ℝ)+ε) := by
  obtain ⟨d,hd,h⟩ := geometric_large k ε he
  refine ⟨d,hd,fun C₀ => ?_⟩
  obtain ⟨C,hC,h'⟩ := h d le_rfl C₀
  refine ⟨C,hC,?_⟩
  intro n hn H V _ _ _ _ ν A q hν hkl hs i
  obtain ⟨R,hr,hb⟩ := h' hn ν A q hν hkl hs
  exact ⟨R,hr i,hb⟩

#print axioms geometric_large
#print axioms geometric
end Cyclic.Orders.Near
