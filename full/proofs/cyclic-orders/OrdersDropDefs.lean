import OrdersOrderedDefs

noncomputable section
namespace Cyclic.Orders.Drop
open Module Ordered Sharp
open scoped Classical
set_option autoImplicit false

variable {H V U : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

abbrev Table (H U : Type) (m r : ℕ) := (Fin m → H) → H → (Fin r → H) → U

structure Controls (Z : Type) [AddCommGroup Z] [Module ℚ Z] {m r : ℕ} (t d : ℕ)
    (T : Table H U m r) (A : H → Prop) (M : H → U →ₗ[ℚ] V) where
  P : H × H × H → Prop
  pop : eps t ≤ Cube.pr P
  mem : ∀ a b c, P (a,b,c) → A a ∧ A b ∧ A c
  W : H → Submodule ℚ V
  dim : ∀ u, finrank ℚ (W u) ≤ d
  ref : H → U →ₗ[ℚ] V
  C1 : H → U →ₗ[ℚ] Z
  C2 : H → U →ₗ[ℚ] Z
  C3 : H → U →ₗ[ℚ] Z
  cheap1 : ∀ a, E m r t (fun p x z => C1 a (T p x z))
  cheap2 : ∀ b, E m r t (fun p x z => C2 b (T p x z))
  cheap3 : ∀ c, E m r t (fun p x z => C3 c (T p x z))
  J1 : H × H × H → U →ₗ[ℚ] V
  J2 : H × H × H → U →ₗ[ℚ] V
  J3 : H × H × H → U →ₗ[ℚ] V
  ker1 : ∀ a b c, P (a,b,c) → (C1 a).ker ≤ (J1 (a,b,c)).ker
  ker2 : ∀ a b c, P (a,b,c) → (C2 b).ker ≤ (J2 (a,b,c)).ker
  ker3 : ∀ a b c, P (a,b,c) → (C3 c).ker ≤ (J3 (a,b,c)).ker
  rem : ∀ a b c, P (a,b,c) → ∀ v, (M a + M b + M c - ref (a+b+c)
    - J1 (a,b,c) - J2 (a,b,c) - J3 (a,b,c)) v ∈ W (a+b+c)

def Lower (m r K : ℕ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (F : Table H V m r),
    B m r n F → ∃ L : V →ₗ[ℚ] V, finrank ℚ (LinearMap.range (LinearMap.id-L)) ≤ K*n^(m+r+1) ∧
      E m r (K*n) (fun p x z => L (F p x z))

def Result {m r : ℕ} (C n : ℕ) (F : Table H V (m+1) r) : Prop :=
  ∃ L : V →ₗ[ℚ] V, finrank ℚ (LinearMap.range (LinearMap.id-L)) ≤ C*n^(m+r+2) ∧
    ∃ (U Z : Type) (_ : AddCommGroup U) (_ : Module ℚ U) (_ : FiniteDimensional ℚ U)
      (_ : AddCommGroup Z) (_ : Module ℚ Z) (_ : FiniteDimensional ℚ Z)
      (T : Table H U m r) (A : H → Prop) (M : H → U →ₗ[ℚ] V),
    finrank ℚ U ≤ C*n^(m+r+1) ∧ B m r (C*n) T ∧
    (∀ a, A a → E m r (C*n) (fun p x z => L (F (Fin.cons a p) x z) - M a (T p x z))) ∧
    Nonempty (Controls Z (C*n) (C*n^(m+r+2)) T A M)

end Cyclic.Orders.Drop
end
