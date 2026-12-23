import LinkBlock

/-! Products preserve height and polynomiality and dominate each factor metric. -/
noncomputable section
namespace Cyclic.Coord
set_option autoImplicit false
variable {ι H : Type} [Fintype ι] [AddCommGroup H] {M : ℕ} {d : ι → ℕ}
  (G : ∀ i, Model (d i))

namespace Interleaved

def projection (i : ι) : Model.Hom (model G) (G i) where
  toFun x := read G x i
  mul x y := read_join G x y i
  level n x hx j hj := hx (key G i j) (by simpa only [model,weight_key])
  lattice x hx := (integral_iff G x).mp hx i

lemma read_inv (x : Vec (dim d)) (i : ι) :
    read G ((model G).inv x) i = (G i).inv (read G x i) :=
  (projection G i).inv x

lemma read_mul (x y : Vec (dim d)) (i : ι) :
    read G ((model G).mul x y) i = (G i).mul (read G x i) (read G y i) :=
  read_join G x y i

theorem distance (x y : Vec (dim d)) (i : ι) :
    (G i).dist (read G x i) (read G y i) ≤ (model G).dist x y :=
  (projection G i).contraction (fun b =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg b)).mpr
      (fun j => norm_le_pi_norm b (key G i j))) x y

lemma read_axis (k : Fin (dim d)) (i : ι) :
    read G (axis k 1) i = 0 ∨ ∃ j, read G (axis k 1) i = axis j 1 := by
  by_cases h : ∃ j, key G i j = k
  · obtain ⟨j,rfl⟩ := h
    right
    refine ⟨j,?_⟩
    have inj : Function.Injective (key G i) := by
      intro r s e
      exact eq_of_heq (Sigma.mk.inj ((order G).symm.injective e)).2
    ext l
    simp only [read,axis,inj.eq_iff]
  · left
    ext j
    exact if_neg (fun e => h ⟨j,e⟩)

theorem height (hG : ∀ i, (G i).PresentationHeight M) :
    (model G).PresentationHeight M := by
  intro j k
  refine all_keys G ?_
  intro i l
  change |read G ((model G).comm (axis j 1) (axis k 1)) i l| ≤ M
  simp only [Model.comm,read_mul,read_inv]
  rcases read_axis G j i with ha|⟨a,ha⟩
  · simp [ha]
  rcases read_axis G k i with hb|⟨b,hb⟩
  · simp [hb]
  rw [ha,hb]
  exact hG i a b l

lemma equiv_pack {p q : ∀ i, Vec (d i)} (h : ∀ i, (G i).EquivMod (p i) (q i)) :
    (model G).EquivMod (pack G p) (pack G q) := by
  apply (integral_iff G _).mpr
  intro i
  rw [read_mul,read_inv,read_pack,read_pack]
  exact h i

theorem polynomial (g : ∀ i, H → Vec (d i)) (hg : ∀ i, (G i).Polynomial (g i)) :
    (model G).Polynomial (fun x => pack G (fun i => g i x)) := by
  intro a x h
  choose c hc he using fun i => hg i a x h
  refine ⟨fun t => pack G (fun i => c i t),?_,fun t => equiv_pack G (fun i => he i t)⟩
  apply ((model G).cube_iff _).mpr
  refine all_keys G ?_
  intro i j
  simp only [model,weight_key,pack_key]
  exact (hc i).boolPoly j

end Interleaved

open Interleaved in
theorem product_polynomial (g : ∀ i, H → Vec (d i))
    (hG : ∀ i, (G i).PresentationHeight M) (hg : ∀ i, (G i).Polynomial (g i)) :
    ∃ D ≤ ∑ i, d i, ∃ U : Model D, U.PresentationHeight M ∧
      ∃ u : H → Vec D, U.Polynomial u ∧
        ∀ x y i, (G i).dist (g i x) (g i y) ≤ U.dist (u x) (u y) := by
  refine ⟨dim d,(dim_eq d).le,model G,height G hG,_,polynomial G g hg,?_⟩
  intro x y i
  simpa only [read_pack] using distance G (pack G (fun i => g i x)) (pack G (fun i => g i y)) i

#print axioms product_polynomial
end Cyclic.Coord
