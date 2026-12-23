import OrdersPlaneUniformFifth
import OrdersCapacityOld

/-! Retain each original entry literally while enlarging a
regular stack. The index map need not be unique. -/
noncomputable section
namespace Cyclic.Orders.Joint.Align
open Finset
open NearFour (Vec Lifts StableGrid)
open NearFour.PairProof (join_lifts)
open NearFour.ShortGrid (Coeff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d k m n : ℕ} [NeZero p]
    {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {Z : ZMod p → Vec d}

def Includes (X : ZMod p → Vec r) (Y : ZMod p → Vec s) :=
  ∃ a : Fin s → Fin r, ∀ x i, X x (a i) = Y x i

omit [NeZero p] in
theorem Includes.trans (h : Includes X Y) (h' : Includes Y Z) : Includes X Z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨a ∘ b,fun x i => (ha x _).trans (hb _ _)⟩

omit [NeZero p] in
theorem Includes.refl (X : ZMod p → Vec r) : Includes X X := ⟨id,fun _ _ => rfl⟩

omit [NeZero p] in
theorem extend (hX : Lifts n X) (hY : Lifts m Y) :
    ∃ d, ∃ Z : ZMod p → Vec d, Lifts (n+m) Z ∧ Includes Z X ∧ Includes Z Y :=
  ⟨_,_,join_lifts hX hY,⟨fun i => i.castAdd s,fun _ _ => Fin.append_left ..⟩,
    ⟨fun i => i.natAdd r,fun _ _ => Fin.append_right ..⟩⟩

def clock (p : ℕ) [NeZero p] (x : ZMod p) : ℝ := x.val / (p:ℝ)

def Clock (X : ZMod p → Vec r) := ∃ i, ∀ x, X x i = clock p x

theorem complete :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ {r : ℕ} (X : ZMod p → Vec r), Lifts n X →
      ∃ d, ∃ Z : ZMod p → Vec d, Lifts (b*n) Z ∧ StableGrid (b*n) Z ∧
        Includes Z X ∧ Clock Z := by
  obtain ⟨b,hb,h⟩ := NearFour.stable_grid 2 (by decide)
  refine ⟨b,hb,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp r X hX
  let γ := fun _ : Fin 1 => (1:ZMod p)
  have he := NearFour.Priority.enlarge hX γ (show n+1 ≤ 2*n by omega)
  obtain ⟨j,Z,hz,hs,ha⟩ := hR hp _ he
  refine ⟨_,Z,hz,hs,⟨fun i => (i.castAdd 1).castAdd j,?_⟩,
    ⟨((0:Fin 1).natAdd r).castAdd j,?_⟩⟩
  · intro x i
    rw [ha,Fin.append_left]
  intro x
  rw [ha,Fin.append_right]
  simp [NearFour.Priority.canonical,γ,clock]

theorem Clock.hits {C K : ℕ} (h : Clock X) (A : Chart.Data n K C X) :
    ∃ i, A.χ i = 1 := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hz,he⟩ := A.graph_lift 1 i
  change (p:ℝ)*X 1 i = (z:ℝ) at hz
  change (z:ZMod p) = A.χ i*1 at he
  rw [hi,clock,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))] at hz
  have hu : ((1:ZMod p).val:ℤ) = z := by exact_mod_cast hz
  exact ⟨i,by rw [← mul_one (A.χ i),← he,← hu,Int.cast_natCast,ZMod.natCast_zmod_val]⟩

#print axioms complete
#print axioms Clock.hits
end Cyclic.Orders.Joint.Align
end
