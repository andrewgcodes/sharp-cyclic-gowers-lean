import SharpDenomVerticalLie

/-! The preimage of the horizontal kernel is a connected rational
direction space, closed under brackets with the entire ambient algebra.
Its action on the vertical subgroup is annihilated by the chosen character. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


theorem lie_level {m n : ℕ} {x y : Vec d} (hx : G.level m x) (hy : G.level n y) :
    G.level (m+n) (lieCoord G x y) := by
  intro k hk
  rw [← unit_expansion x, ← unit_expansion y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,lieCoord_axis]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : G.w j < n
  · rw [hy j hj,zero_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : G.w i < m
  · rw [hx i hi,zero_smul,smul_zero]
  rw [G.bracket_low i j k (by omega),smul_zero,smul_zero]

theorem lie_vertical (a : Horiz G) (x : Middle G) (z : Top G) :
    lieCoord G (s G a) (V G x z) = lift G 3 (D G a x) := by
  have ht : lieCoord G (s G a) (lift G 3 z) = 0 :=
    G.level_four (lie_level G (G.level_one _) (level_lift G _ z))
  rw [V,map_add,ht,add_zero]
  have h := lie_level G (G.level_one (s G a)) (level_lift G 2 x)
  apply part_ext G
  · rw [part_other G 1 _ (by decide : 1 ≠ 3)]
    exact funext fun i => h (place G 1 i).val (by rw [(place G 1 i).property]; decide)
  · rw [part_other G 2 _ (by decide : 2 ≠ 3)]
    exact funext fun i => h (place G 2 i).val (by rw [(place G 2 i).property]; decide)
  · rw [part_lift,lie_D]

theorem lie_V_V (x y : Middle G) (z w : Top G) :
    lieCoord G (V G x z) (V G y w) = 0 :=
  G.level_four (lie_level G (level_V G x z) (level_V G y w))

theorem lie_any_V (g : Vec d) (x : Middle G) (z : Top G) :
    lieCoord G g (V G x z) = lift G 3 (D G (part G 1 g) x) := by
  conv_lhs => rw [← point_parts G g,point,map_add,LinearMap.add_apply,lie_V_V,add_zero]
  exact lie_vertical _ _ _ _

variable (χ : Z (count G 3))

def passive := (kernel G χ).comap (part G 1)

theorem mem_passive (g : Vec d) : g ∈ passive G χ ↔ part G 1 g ∈ kernel G χ := Iff.rfl

theorem passive_ideal (x y : Vec d) : lieCoord G x y ∈ passive G χ := by
  have h := lie_level G (G.level_one x) (G.level_one y)
  have hz : part G 1 (lieCoord G x y) = 0 := funext fun i =>
    h (place G 1 i).val (by rw [(place G 1 i).property]; decide)
  rw [mem_passive,hz]
  exact (kernel G χ).zero_mem

theorem passive_connected : IsConnected (passive G χ : Set (Vec d)) :=
  (passive G χ).convex.isConnected ⟨0,(passive G χ).zero_mem⟩

theorem passive_closed : IsClosed (passive G χ : Set (Vec d)) :=
  (kernel_closed G χ).preimage (part G 1).continuous_of_finiteDimensional

theorem passive_codim :
    Module.finrank ℝ (Vec d ⧸ passive G χ) = (M G χ).rank := by
  let φ := (kernel G χ).mkQ.comp (part G 1)
  have he : Function.Surjective φ := by
    intro x
    obtain ⟨a,ha⟩ := (kernel G χ).mkQ_surjective x
    exact ⟨s G a, by rw [show φ (s G a) = (kernel G χ).mkQ (part G 1 (s G a)) from rfl,
      s,part_lift,ha]⟩
  have hk : φ.ker = passive G χ := by
    rw [show φ = (kernel G χ).mkQ.comp (part G 1) from rfl,LinearMap.ker_comp,
      Submodule.ker_mkQ]
    rfl
  rw [← hk]
  exact (φ.quotKerEquivOfSurjective he).finrank_eq.trans (kernel_codim G χ)

theorem passive_lie (g : Vec d) :
    g ∈ passive G χ ↔ ∀ x z,
      pairing χ (part G 3 (lieCoord G g (V G x z))) = 0 := by
  simp only [mem_passive,mem_kernel,lie_any_V,part_lift]
  exact ⟨fun h x _ => h x,fun h x => h x 0⟩

#print axioms passive_ideal
#print axioms passive_codim
#print axioms passive_lie
end Cyclic.Sharp.Vertical
end
