import OrdersBalanceProduct
import OrdersDenomMatrix

/-! Interleaving preserves unit heights and smooth lattice retractions.
The latter are only coordinate maps, so their products require no
choice of sections on a quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil.Interleaved
open scoped ContDiff
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {d e : ι → ℕ} (G : ∀ i, Model (d i)) (K : ∀ i, Model (e i))

lemma read_axis_cases (i : ι) (a : Fin (dim d)) :
    (∀ t, read G (axis a t) i = 0) ∨
      ∃ j : Fin (d i), ∀ t, read G (axis a t) i = axis j t := by
  by_cases h : ∃ j, key G i j = a
  · obtain ⟨j,rfl⟩ := h
    refine Or.inr ⟨j,fun t => ?_⟩
    funext l
    simp [read,axis,key]
  left
  intro t
  funext j
  exact if_neg (fun he => h ⟨j,he⟩)

lemma read_comm (i : ι) (x y : Vec (dim d)) :
    read G ((model G).comm x y) i = (G i).comm (read G x i) (read G y i) := by
  simp only [Model.comm,read_mul,read_inv]

lemma comm_cases (i : ι) (a b : Fin (dim d)) :
    (∀ t u, read G ((model G).comm (axis a t) (axis b u)) i = 0) ∨
      ∃ j l : Fin (d i), ∀ t u, read G ((model G).comm (axis a t) (axis b u)) i =
        (G i).comm (axis j t) (axis l u) := by
  rcases read_axis_cases G i a with ha | ⟨j,hj⟩
  · left
    intro t u
    rw [read_comm,ha,Model.comm,Model.zero_mul,Model.mul_zero,Model.mul_inv]
  rcases read_axis_cases G i b with hb | ⟨l,hl⟩
  · left
    intro t u
    rw [read_comm,hb,Model.comm,Model.mul_zero,Model.zero_mul,Model.mul_inv]
  exact Or.inr ⟨j,l,fun t u => by rw [read_comm,hj,hl]⟩

theorem unit_heights (hr : ∀ i, (G i).Rationality 1) (hp : ∀ i, (G i).PresentationHeight 1) :
    (model G).Rationality 1 ∧ (model G).PresentationHeight 1 := by
  constructor
  · intro a b
    refine all_keys G ?_
    intro i k
    change Model.RatHeight 1 (deriv (fun t : ℝ => deriv (fun u : ℝ =>
      read G ((model G).comm (axis a t) (axis b u)) i k) 0) 0)
    rcases comm_cases G i a b with hz | ⟨j,l,h⟩
    · exact ⟨0,by simp [hz],by decide,by decide⟩
    simp only [h]
    exact hr i j l k
  intro a b
  refine all_keys G ?_
  intro i k
  change |read G ((model G).comm (axis a 1) (axis b 1)) i k| ≤ _
  rcases comm_cases G i a b with hz | ⟨j,l,h⟩
  · simp [hz]
  rw [h]
  exact hp i j l k

lemma step_const [Nonempty ι] {k : ℕ} (h : ∀ i, (G i).step = k) :
    (model G).step = k := by
  change Finset.univ.sup (fun i => (G i).step) = _
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h i).symm.le.trans (Finset.le_sup (f := fun i => (G i).step) (Finset.mem_univ i))

def mapComponents (f : ∀ i, Vec (d i) → Vec (e i)) (x : Vec (dim d)) : Vec (dim e) :=
  pack K (fun i => f i (read G x i))

lemma read_components (f : ∀ i, Vec (d i) → Vec (e i)) (x : Vec (dim d)) (i : ι) :
    read K (mapComponents G K f x) i = f i (read G x i) := read_pack K _ _

lemma integral_components {f : ∀ i, Vec (d i) → Vec (e i)}
    (hf : ∀ i x, integral x → integral (f i x)) (x : Vec (dim d)) (hx : integral x) :
    integral (mapComponents G K f x) := by
  apply (integral_iff K _).mpr
  intro i
  rw [read_components]
  exact hf i _ ((integral_iff G _).mp hx i)

def mapHom (f : ∀ i, (G i).Hom (K i)) : (model G).Hom (model K) where
  toFun := mapComponents G K (fun i => (f i).toFun)
  mul x y := by
    apply ext_read K
    intro i
    rw [read_components,read_mul,read_mul,read_components,read_components,(f i).mul]
  level m x hx := by
    refine all_keys K ?_
    intro i j hj
    have hl := (f i).level _ _ ((projection G i).level m x hx)
    rw [mapComponents,pack_key]
    exact hl j (by simpa only [model,weight_key] using hj)
  lattice := integral_components G K (fun i => (f i).lattice)

theorem product_retraction (f : ∀ i, (G i).Hom (K i)) (L : ∀ i, Vec (e i) → Vec (d i))
    (h : ∀ i, Tri.Retraction (f i) (L i)) :
    Tri.Retraction (mapHom G K f) (mapComponents K G L) := by
  constructor
  · apply continuous_pi
    refine all_keys K ?_
    intro i j
    simp only [mapHom,mapComponents,pack_key]
    exact (continuous_apply j).comp
      ((h i).cont.comp (continuous_pi fun k => continuous_apply (key G i k)))
  · apply contDiff_pi.mpr
    refine all_keys G ?_
    intro i j
    simp only [mapComponents,pack_key]
    exact (contDiff_apply ℝ ℝ j).comp
      ((h i).smooth.comp (contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (key K i k)))
  · intro x
    apply ext_read G
    intro i
    rw [read_components,mapHom]
    exact (congrArg (L i) (read_components G K (fun j => (f j).toFun) x i)).trans ((h i).left _)
  exact integral_components K G (fun i => (h i).lattice)

#print axioms unit_heights
#print axioms product_retraction
end Cyclic.Orders.Nil.Interleaved
end
