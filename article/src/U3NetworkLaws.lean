import U3NetworkDefs

/-! Probability laws on a fixed finite alphabet. The entropy conventions are
those of CubicTools, so logarithms in the proof are natural. -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G] {A : Finset G} {X Y : Law G}
variable {a n l k : ℕ}

def On (A : Finset G) (X : Law G) := ∀ x, 0 < X.mass x → x ∈ A

omit [AddCommGroup G] in
lemma On.out (h : On A X) {x : G} (hx : x ∉ A) : X.mass x = 0 :=
  le_antisymm (le_of_not_gt (fun h' => hx (h x h'))) (X.nn x)

def On.restrict (h : On A X) : Law ↥A where
  mass x := X.mass x
  nn x := X.nn _
  total := by
    refine (sum_finset_coe X.mass A).trans ?_
    exact (sum_subset (subset_univ A) (fun _ _ hx => h.out hx)).trans X.total

omit [AddCommGroup G] in
lemma On.recover (h : On A X) : h.restrict.map Subtype.val = X := by
  apply Law.avg_ext
  intro f
  rw [Law.avg_map]
  change (∑ x : ↥A, (fun y => X.mass y * f y) x.val) = _
  refine (sum_finset_coe (fun y => X.mass y * f y) A).trans ?_
  exact sum_subset (subset_univ A) (fun _ _ hx => by rw [h.out hx,zero_mul])

omit [AddCommGroup G] in
lemma On.entropy (h : On A X) : h.restrict.H = X.H :=
  (Law.H_map_inj h.restrict Subtype.val Subtype.val_injective).symm.trans
    (congrArg Law.H h.recover)

omit [AddCommGroup G] in
lemma On.bound (h : On A X) : X.H ≤ Real.log (len A) := by
  rw [← h.entropy]
  simpa only [len,Fintype.card_coe] using h.restrict.H_card

omit [AddCommGroup G] in
lemma On.transfer (h : On A X) (ha : A.Nonempty) {P : G → Prop} (hh : 1/2 ≤ X.probability P) :
    ∃ S ⊆ A, len A * Real.exp (-(2*(Real.log (len A) - X.H + 1))) ≤ len S ∧
      ∀ x ∈ S, P x := by
  let : Nonempty ↥A := ha.to_subtype
  let S := univ.filter (fun y : ↥A => P y)
  have hs : 1/2 ≤ h.restrict.probability (fun y => P y) := by
    rw [← h.recover,Law.probability,Law.avg_map] at hh
    exact hh
  have hu := Law.mass_transfer _ _ hs
  rw [Law.unif_prob,Fintype.card_coe,h.entropy,le_div_iff₀ (by exact Cube.len_pos ha)] at hu
  refine ⟨S.image Subtype.val,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  · unfold len
    rw [card_image_of_injective _ Subtype.val_injective,mul_comm]
    exact hu
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2

def uniform (A : Finset G) (ha : A.Nonempty) : Law G :=
  haveI := ha.to_subtype
  (Law.unif ↥A).map Subtype.val

omit [AddCommGroup G] in
lemma uniform_on (ha : A.Nonempty) : On A (uniform A ha) := by
  intro x h
  unfold uniform at h
  obtain ⟨y,_,rfl⟩ := (Law.map_support _ _ _).mp h
  exact y.property

omit [AddCommGroup G] in
lemma uniform_H (ha : A.Nonempty) : (uniform A ha).H = Real.log (len A) := by
  unfold uniform
  rw [Law.H_map_inj _ _ Subtype.val_injective,Law.unif_H,Fintype.card_coe]
  rfl

omit [AddCommGroup G] in
lemma uniform_self (ha : A.Nonempty) :
    (uniform A ha).avg (uniform A ha).mass = (len A)⁻¹ := by
  unfold uniform
  rw [Law.avg_map]
  let : Nonempty ↥A := ha.to_subtype
  apply (Law.avg_congr _ (g := fun _ => (len A)⁻¹) _).trans (Law.avg_const _ _)
  intro x _
  rw [Law.mass_map]
  simp only [Subtype.val_injective.eq_iff,sum_ite_eq',mem_univ,if_true,Law.unif,
    Fintype.card_coe,len]

lemma On.conv (hx : On A X) (hy : On A Y) : On (A+A) (X.conv Y) := by
  intro t ht
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := (Law.map_support _ _ _).mp ht
  rw [Law.prod_mass] at hxy
  exact add_mem_add (hx _ (pos_of_mul_pos_left hxy (Y.nn _)))
    (hy _ (pos_of_mul_pos_right hxy (X.nn _)))

lemma On.posterior (hx : On A X) {z : G} (hz : 0 < (X.link Y).mass z) :
    On A (X.posterior Y z) := by
  intro x h
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := (Law.map_support _ _ _).mp h
  have hh := ((X.prod Y).post_support Law.delta hz hp).2
  rw [Law.prod_mass] at hh
  exact hx a (pos_of_mul_pos_left hh (Y.nn b))

omit [AddCommGroup G] in
lemma compact_on (A : Finset G) : IsCompact {p : Law G | On A p} := by
  have he : {p : Law G | On A p} = ⋂ x : {x : G // x ∉ A}, {p : Law G | p.mass x = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h x => h.out x.property,fun h x hx => by
      by_contra hn
      exact hx.ne' (h ⟨x,hn⟩)⟩
  rw [he]
  exact Law.lawCompact.of_isClosed_subset
    (isClosed_iInter (fun _ => isClosed_eq (Law.mass_cont _) continuous_const)) (Set.subset_univ _)

def score (p : Law G × Law G) : ℝ := 1000 * p.1.rd p.2 - (p.1.H + p.2.H)

def Minimal (A : Finset G) (X Y : Law G) := On A X ∧ On A Y ∧
  ∀ P Q : Law G, On A P → On A Q → score (X,Y) ≤ score (P,Q)

theorem minimize (ha : A.Nonempty) : ∃ X Y : Law G, Minimal A X Y := by
  have hc : Continuous (score (G := G)) :=
    (continuous_const.mul (Law.rd_cont Prod.fst Prod.snd continuous_fst continuous_snd)).sub
      ((Law.H_cont Prod.fst continuous_fst).add (Law.H_cont Prod.snd continuous_snd))
  have hu := uniform_on ha
  obtain ⟨z,hz,h⟩ := ((compact_on A).prod (compact_on A)).exists_isMinOn
    ⟨(uniform A ha,uniform A ha),hu,hu⟩ hc.continuousOn
  exact ⟨z.1,z.2,hz.1,hz.2,fun P Q hp hq => h (show (P,Q) ∈
    {p : Law G | On A p} ×ˢ {p : Law G | On A p} from ⟨hp,hq⟩)⟩

#print axioms minimize
#print axioms On.transfer

end Cyclic.U3Network
end
