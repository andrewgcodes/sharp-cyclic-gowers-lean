import OrdersRadixChainTable

/-! Scaling a genuine line by a fixed real coefficient
preserves its four-term equalities. Each row can be read
at every requested scale on the original triple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}
variable {r : ℕ} {axis : Fin r → Fin 3} {β : Fin r → Low p → ZMod P}


def Genuine (H : Table p n) (D : Point (ZMod p) → Prop) (i : Fin 3) :=
  TrueLines D i H.val ∧ ∀ z, projected D i z → ∀ t, |H.val z t| ≤ H.bound t / 8

variable {H : Table p n}

theorem Genuine.targets (h : Genuine H D i) : TrueLines D i H.targets := by
  intro j u a b c d ha hb hc hd ho he
  let t := H.number.symm j
  have hh := h.1 t.1 u a b c d ha hb hc hd ho he
  change H.atScale a t + H.atScale b t = H.atScale c t + H.atScale d t
  unfold Table.atScale
  rw [← mul_add,← mul_add,← add_div,← add_div,hh]

variable (H₀ : Fin r → Table p n)

def requestAt (i : Fin r) (t : Fin (H₀ i).rows) (k : ℕ) :
    Requests (fun j => (H₀ j).width) :=
  ⟨i,(H₀ i).chain t k⟩

theorem reads_table (axis : Fin r → Fin 3) (i : Fin r) (t : Fin (H₀ i).rows)
    (x : Point (ZMod p)) :
    reads n ((H₀ i).depth t) axis (fun j => (H₀ j).targets) (requestAt H₀ i t) x
      ((H₀ i).bound t) ((H₀ i).val (pairAt (axis i) x) t) := by
  intro k hk
  exact (H₀ i).chain_eq _ t hk

#print axioms Genuine.targets
#print axioms reads_table

end Cyclic.Orders.Joint.Radix
end
