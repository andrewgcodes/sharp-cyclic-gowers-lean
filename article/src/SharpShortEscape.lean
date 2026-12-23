import SharpShortEscapeApprox
import SharpShortEscapeMoment

/-! Escape from the skew horizontal obstruction. A large hit set
produces a common approximate annihilator from a fixed finite list.
Its first few multiples cannot all have zero mean on the orbit. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}

namespace Escape

lemma finite_approx (d : ℕ) (R δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Finset (Z d), (∀ k ∈ K, k ≠ 0) ∧
    ∀ q : Vec d, q ≠ 0 → ‖q‖ ≤ R → ∃ k ∈ K,
      ∀ x : Vec d, ‖x‖ ≤ 1 → (∃ m : ℤ, q ⬝ᵥ x = m) → ∃ z : ℤ, |pairing k x - z| ≤ δ := by
  let η := δ / ((d:ℝ)+1)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,H⟩ := approximate d R η hp
  refine ⟨K,hK,?_⟩
  intro q hq hr
  obtain ⟨k,hk,l,hl⟩ := H q hq hr
  refine ⟨k,hk,?_⟩
  rintro x hx ⟨m,hm⟩
  have hn := dot_bound hl hx
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,hm,abs_sub_comm] at hn
  refine ⟨l*m,?_⟩
  rw [Int.cast_mul]
  have hd : ((d:ℝ)+1)*η = δ := mul_div_cancel₀ _ (by positivity)
  exact hn.trans (by linarith)

def family (N : ℕ) (K : Finset (Z d)) : Finset (Z d) :=
  (K.biUnion fun k => (univ : Finset (Fin N × Fin N)).image fun t =>
    t.1.val • k - t.2.val • k).erase 0

lemma family_mem {N : ℕ} {K : Finset (Z d)} {k : Z d} (hk : k ∈ K) (h₀ : k ≠ 0)
    {i j : Fin N} (hij : i ≠ j) : i.val • k - j.val • k ∈ family N K :=
  mem_erase.mpr ⟨sub_ne_zero.mpr ((multiple_inj h₀).ne hij),
    mem_biUnion.mpr ⟨k,hk,mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩⟩⟩

theorem bound (B : LinearMap.BilinForm ℝ (Vec d))
    (hB : ∀ x y, Coord.integral x → Coord.integral y → ∃ m : ℤ, B x y = m)
    (hne : ∃ x y, B x y ≠ B y x) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (Z d), (∀ k ∈ S, k ≠ 0) ∧ ∀ (p : ℕ) [NeZero p] (a : Vec d),
      Coord.integral ((p:ℝ) • a) → (∀ k ∈ S, ¬∃ z : ℤ, pairing k a = z) →
      ∀ c b : ℝ, Cube.pr (fun h : ZMod p => Obstruction B a c b h.val) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
  have hN' : 0 < N := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 4/ε) hN)
  have he : 4 ≤ ε * (N:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hN).le
  obtain ⟨δ,hδ,hlarge⟩ := kernel_near hN'
  obtain ⟨R,hR⟩ := row_exists B hne
  obtain ⟨K,hK,happrox⟩ := finite_approx d R δ hδ
  refine ⟨family N K,fun _ h => (mem_erase.mp h).1,?_⟩
  intro p _ a ha hav c b
  let P := fun h : ZMod p => Obstruction B a c b h.val
  by_contra! h
  obtain ⟨u,hu⟩ := Cube.pr_exists (hε.trans h)
  let D : Set (Vec d) := (fun x : ZMod p => frac a x.val - frac a u.val) '' {x | P x}
  have hs (x : ZMod p) (hx : P x) : Obstruction B a c b (x.val:ℤ) := by
    rw [Int.cast_natCast]
    exact hx
  have hi : ∀ x ∈ D, ∀ y ∈ D, ∃ m : ℤ, row B x ⬝ᵥ y = m := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [Int.cast_natCast] using skew_integer hB (hs x hx) (hs y hy) (hs u hu)
  have hd : ∀ x ∈ D, ‖x‖ ≤ 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact frac_diff _ _ _
  obtain ⟨q,hq,hb,hint⟩ := hR D hd hi
  obtain ⟨k,hk,hclose⟩ := happrox q hq hb
  refine h.not_ge (concentration_le ha k (frac a u.val)
    (fun _ _ hij => hav _ (family_mem hk (hK k hk) hij)) hN' he P ?_)
  intro x hx
  exact hlarge _ (hclose _ (frac_diff _ _ _) (hint _ ⟨x,hx,rfl⟩))

end Escape

theorem escape (B : LinearMap.BilinForm ℝ (Vec d))
    (hB : ∀ x y, Coord.integral x → Coord.integral y → ∃ m : ℤ, B x y = m)
    (hne : ∃ x y, B x y ≠ B y x) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (Z d), (∀ k ∈ S, k ≠ 0) ∧ ∀ (p : ℕ) [NeZero p] (a : Vec d),
      Coord.integral ((p:ℝ) • a) → (∀ k ∈ S, ¬∃ z : ℤ, pairing k a = z) →
      ∀ c b : ℝ, Cube.pr (fun h : ZMod p => ∃ z : ℤ,
        c + (h.val:ℝ)*b - B (fun i => Int.fract ((h.val:ℝ)*a i)) a -
          B a (fun i => (⌊(h.val:ℝ)*a i⌋:ℝ)) = z) ≤ ε :=
  Escape.bound B hB hne ε hε

theorem escape_statement : EscapeStatement := fun B => escape B

#print axioms escape
#print axioms escape_statement
end Cyclic.Sharp.Balance
end
