import OrdersCoordExactFourBasis
import OrdersCoordExactFourBlocks

/-! Assemble the state interface at explicit radii. The lift bound T
enters only the number of blocks, never the state size or shift radius. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Finset Module
open scoped Classical
set_option autoImplicit false
variable {m r h u q M P p : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {D D' T W B : ℝ}

theorem assemble (F : System (lattice γ χ) h D)
    (C : Cut m r h u T) (hY : C.Y = F.omitLong W)
    (G : System (C.projected γ χ) q D')
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hB : 0 ≤ B) (hW : 0 < W) (hhalf : W < 1/2)
    (hi : ∀ v, Coord.integral v → Coord.integral (C.b v))
    (hb : ∀ v, ‖C.b v‖ ≤ B * ‖v‖)
    (hscale : (2*D/W)*B⁻¹ < 1) (hproj : D' ≤ B) (hq : (q:ℝ) ≤ B)
    (hP : 0 < P) (hM : h*P ≤ M)
    (hbudget : 2*D*((q:ℝ)*(4+(q:ℝ)*(4*D'))+1+T) ≤ P*W) :
    Nonempty (Projection γ χ u q B W M) := by
  obtain ⟨L,hL⟩ := C.lift_map
  have hlen := C.basis_bound F G hD' (by linarith) hY
  refine ⟨{
    extra := C.b.comp (LinearMap.snd ℝ _ _)
    R := G.pack.comp L
    proj := G.pack.comp C.K.mkQ
    act := C.read.comp G.unpack
    basis := G.basis
    dual := G.coeff
    extra_integer := fun x _ hx => hi _ hx
    extra_bound := fun x => (hb x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hB)
    proj_bound := fun x => (G.pack_le hD' (C.K.mkQ x)).trans
      (mul_le_mul hproj (Submodule.Quotient.norm_mk_le _ _) (norm_nonneg _) hB)
    act_bound := fun x => (C.read_le _).trans ((G.unpack_le x).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    basis_bound := fun i => (G.basis_norm i).trans_le ((hlen i).trans hproj)
    reconstruct := G.reconstruct
    dual_basis := G.coeff_basis
    small := ?_
    blocks := ?_ }⟩
  · intro y l v hl hv hs
    have hx := pair_mem hl hv
    have hy : C.Y (l,v) = 0 := by
      rw [hY]
      exact F.kill_small hD hW hx
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hscale)
    have hm : C.K.mkQ (l,v) ∈ C.projected γ χ :=
      (C.mem_projected _ _).mpr ⟨_,hx,hy,rfl⟩
    refine ⟨congrArg G.pack (hL (l,v) hy),?_,?_⟩
    · change C.read (G.unpack (G.pack (C.K.mkQ (l,v)))) = l
      rw [G.unpack_pack hm,C.read_mk]
    change Coord.integral (G.coeff (G.pack (C.K.mkQ (l,v))))
    rw [G.coeff_pack]
    exact G.integer _ hm
  intro ω d hω hd hint
  have hmem := G.correction_mem ω d hint
  obtain ⟨x,hx,hy,he,hx'⟩ := C.lift γ χ hmem
  have hnorm := G.correction_norm hlen ω d hω hd
  have hc := hx'.trans (add_le_add (add_le_add hnorm le_rfl) le_rfl)
  rw [hY] at hy
  rw [LinearMap.comp_apply,← he,C.read_mk]
  exact F.blocks hW.le hhalf hP hM hx hy
    ((mul_le_mul_of_nonneg_left hc (by positivity)).trans hbudget)

#print axioms assemble
end Cyclic.Orders.NearFour.Exact.Grid
