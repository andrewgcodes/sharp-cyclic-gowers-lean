import SharpDenomBalanceRigidity

/-! Finiteness of presentations of fixed dimension and bounded height,
and the exact correspondence between characters and layer tests. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

section
variable {G} {k : ℕ} {l : Z (count G k)}

theorem liftZ_some (L : Test G) (hk : L.k = k) (hl : L.l = liftZ G k l) :
    partZ G k L.l = l ∧ l ≠ 0 := by
  have he : partZ G k L.l = l := by rw [hl,partZ_liftZ]
  exact ⟨he,he ▸ L.part_ne hk⟩
end

theorem one_iff (l : Z (count G 1)) :
    (∃ L : Test G, L.k = 1 ∧ L.l = liftZ G 1 l) ↔ l ≠ 0 := by
  constructor
  · rintro ⟨L,hk,hl⟩
    exact (liftZ_some L hk hl).2
  · exact fun h => ⟨Test.one G l h,rfl,rfl⟩

theorem two_iff (l : Z (count G 2)) :
    (∃ L : Test G, L.k = 2 ∧ L.l = liftZ G 2 l) ↔
      l ≠ 0 ∧ ∀ a b, pairing l (C G a b) = 0 := by
  constructor
  · rintro ⟨L,hk,hl⟩
    obtain ⟨he,hn⟩ := liftZ_some L hk hl
    exact ⟨hn,he ▸ L.kills_C hk⟩
  · exact fun h => ⟨Test.two G l h.1 h.2,rfl,rfl⟩

theorem three_iff (l : Z (count G 3)) :
    (∃ L : Test G, L.k = 3 ∧ L.l = liftZ G 3 l) ↔
      l ≠ 0 ∧ ∀ a x, pairing l (D G a x) = 0 := by
  constructor
  · rintro ⟨L,hk,hl⟩
    obtain ⟨he,hn⟩ := liftZ_some L hk hl
    exact ⟨hn,he ▸ L.kills_D hk⟩
  · exact fun h => ⟨Test.three G l h.1 h.2,rfl,rfl⟩

theorem finite_models (d H : ℕ) : Set.Finite {G : Model d | G.PresentationHeight H} := by
  let X := {G : Model d | G.PresentationHeight H}
  let w : X → Fin d → Fin 4 := fun g i => ⟨g.val.w i,Nat.lt_succ_of_le (g.val.degree i)⟩
  have c (g : X) (i j k : Fin d) : ∃ z : Set.Icc (-(H:ℤ)) (H:ℤ),
      g.val.comm (axis i 1) (axis j 1) k = (z.val:ℝ) := by
    obtain ⟨z,hz⟩ := g.val.comm_integral i j k
    have h : |g.val.comm (axis i 1) (axis j 1) k| ≤ (H : ℝ) := g.property i j k
    rw [hz,abs_le] at h
    have h' : -(H:ℤ) ≤ z ∧ z ≤ (H:ℤ) := by exact_mod_cast h
    exact ⟨⟨z,h'⟩,hz⟩
  choose C hC using c
  have hinj : Function.Injective (fun g : X => (w g,C g)) := by
    intro g g' he
    obtain ⟨hw,hc⟩ := Prod.mk.inj he
    apply Subtype.ext
    apply Rigidity.model_ext
    · exact funext fun i => congrArg Fin.val (congrFun hw i)
    · intro i j
      funext k
      rw [hC,hC,hc]
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

#print axioms two_iff
#print axioms three_iff
#print axioms finite_models
end Cyclic.Sharp.Balance
end
