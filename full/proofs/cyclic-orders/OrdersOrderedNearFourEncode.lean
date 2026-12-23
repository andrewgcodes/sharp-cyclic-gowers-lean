import OrdersOrderedNearFourAvoid
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift

variable [NeZero p]

abbrev Digit (n : ℕ) := ↥(Finset.Icc (-((2:ℤ)^n+1)) (2^n+1))
abbrev Patterns (p n : ℕ) := Σ d : Fin (n+1),
  Finset (ZMod p) × (ZMod p → Fin d.val → ZMod p × Digit n)

def fromPoint (y : ZMod p × Digit n) : ℝ := (y.1.val:ℝ)/p + y.2.val
def fromPattern (y : Patterns p n) : Submodule ℝ (ZMod p → ℝ) :=
  aff (fun x => x ∈ y.2.1) (d := y.1.val) (fun x i => fromPoint (y.2.2 x i)) ℝ

theorem allPatterns {Z : ZMod p → Vec d} (hz : Lifts n Z) (S : Finset (ZMod p)) :
    aff (fun x => x ∈ S) Z ℝ ∈ univ.image (fromPattern (p := p) (n := n)) := by
  have h (x) (i) : ∃ y : ZMod p × Digit n, fromPoint y = Z x i := by
    obtain ⟨a,ha⟩ := hz.character i
    obtain ⟨m,hm⟩ := ha x
    have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
    have h1 : ((a*x).val:ℝ)/p < 1 := (div_lt_one hp).mpr (by exact_mod_cast (a*x).val_lt)
    have h0 : 0 ≤ ((a*x).val:ℝ)/p := by positivity
    have hh := abs_le.mp (hz.bound x i)
    have hm' : -(2^n+1:ℝ) ≤ m ∧ (m:ℝ) ≤ 2^n+1 := by constructor <;> linarith
    refine ⟨(a*x,⟨m,mem_Icc.mpr (by exact_mod_cast hm')⟩),hm.symm⟩
  choose f hf using h
  let y : Patterns p n := ⟨⟨d,Nat.lt_succ_of_le hz.size⟩,S,f⟩
  refine mem_image.mpr ⟨y,mem_univ _,?_⟩
  change aff _ (fun x i => fromPoint (f x i)) ℝ = _
  simp only [hf]
  rfl

variable [AddCommGroup V] [Module ℝ V]

theorem encode (n : ℕ) (q : ZMod p → V) :
    ∃ v : ZMod p → ℕ,
      (∀ x y z t, q x + q y = q z + q t → v x + v y = v z + v t) ∧
      ∀ (S : Finset (ZMod p)) {d : ℕ} (Z : ZMod p → Vec d), Lifts n Z →
        ∀ (U : Vec d →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ S, (v x:ℝ) = b + U (Z x)) →
          ∃ (T : Vec d →ₗ[ℝ] V) (c : V), ∀ x ∈ S, q x = c + T (Z x) := by
  obtain ⟨d,w,g,hw,he⟩ := integer_model q
  obtain ⟨f,hf⟩ := avoid w (univ.image (fromPattern (p := p) (n := n)))
  let M := univ.sup fun x => (f (w x)).natAbs
  let v := fun x => (f (w x) + (M:ℤ)).toNat
  have hv (x) : (v x:ℤ) = f (w x) + M := by
    have : (f (w x)).natAbs ≤ M := le_sup (f := fun x => (f (w x)).natAbs) (mem_univ x)
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨v,?_,?_⟩
  · intro x y z t hh
    have h := congrArg f (he _ _ _ _ hh)
    rw [map_add,map_add] at h
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add,Int.natCast_add,hv,hv,hv,hv]
    omega
  · intro S j Z hZ U b hu
    have h' : (fun x => (f (w x):ℝ)) ∈ aff (fun x => x ∈ S) Z ℝ := by
      refine ⟨U,b-M,fun x hx => ?_⟩
      have h₁ := congrArg (fun z : ℤ => (z:ℝ)) (hv x)
      simp only [Int.cast_natCast,Int.cast_add] at h₁
      linarith only [hu x hx,h₁]
    exact reconstruct q w g hw (hf _ (allPatterns hZ S) h')

end GraphLift
end Cyclic.Orders.NearFour
end
