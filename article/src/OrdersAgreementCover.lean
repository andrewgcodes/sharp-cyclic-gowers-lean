import OrdersCommonDefs
import OrdersGowersCollision
import OrdersDescentChord

/-! Pullback on the whole cube probability space and restriction
to a single translated section of a prime power reduction. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false

variable {H K : Type} [AddCommGroup H] [AddCommGroup K] {k : ℕ}

def mapCube (ρ : K →+ H) (q : Params k K) : Params k H := (ρ ∘ q.1, ρ q.2)

lemma map_slot (ρ : K →+ H) (q : Params k K) (w : Word k) :
    ρ (slot w q) = slot w (mapCube ρ q) := by
  simp only [slot,Gowers.vertex,mapCube,map_add,map_sum,Function.comp_apply]

lemma map_pr [Fintype H] [Fintype K] (ρ : K →+ H) (hr : Function.Surjective ρ)
    (P : Params k H → Prop) : pr (fun x => P (mapCube ρ x)) = pr P := by
  refine Chord.pullback (Chord.map_unif _ ?_ ?_) P
  · intro x y
    exact Prod.ext (funext fun i => map_add ρ _ _) (map_add ρ _ _)
  · intro q
    choose h hh using fun i => hr (q.1 i)
    obtain ⟨x,hx⟩ := hr q.2
    exact ⟨(h,x),Prod.ext (funext hh) hx⟩

lemma map_exact [Fintype H] [Fintype K] (ρ : K →+ H) (hr : Function.Surjective ρ)
    {V : Type} [AddCommGroup V] (A : H → Prop) (q : H → V) :
    pr (exactCube (d := k) (A ∘ ρ) (q ∘ ρ)) = pr (exactCube (d := k) A q) := by
  rw [← map_pr ρ hr]
  apply congrArg pr
  funext c
  simp only [exactCube,inside,Function.comp_apply,map_slot]

variable {p a b c : ℕ}

def project (p b : ℕ) (h : a ≤ c) : Domain p c b →+ Domain p a b :=
  let π := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^a))
  ⟨⟨fun x i => π (x i),funext fun _ => map_zero π⟩,fun _ _ => funext fun _ => map_add π _ _⟩

lemma project_cast (h : a ≤ c) (z : Fin b → ℤ) :
    project p b h (fun i => (z i : ZMod (p^c))) = fun i => (z i : ZMod (p^a)) :=
  funext fun _ => map_intCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^a))) _

def sectionAt (v : Domain p c b) (x : Domain p a b) : Domain p c b :=
  fun i => (x i).val + v i

variable [NeZero p]

lemma project_section (h : a ≤ c) {v : Domain p c b} (hv : project p b h v = 0)
    (x : Domain p a b) : project p b h (sectionAt v x) = x := by
  funext i
  let π := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^a))
  have h₁ : π (v i) = 0 := congrFun hv i
  change π ((x i).val + v i) = x i
  rw [map_add,map_natCast,h₁,add_zero,ZMod.natCast_zmod_val]

lemma project_onto (p b : ℕ) [NeZero p] (h : a ≤ c) :
    Function.Surjective (project p b h) :=
  fun x => ⟨_,project_section h (map_zero _) x⟩

/-- Averaging the zero-projection offsets along a section gives the
uniform measure, since every point has a unique such decomposition. -/
def bySection (p b : ℕ) [NeZero p] (h : a ≤ c) :
    (project p b h).ker × Domain p a b ≃ Domain p c b where
  toFun z := sectionAt z.1.val z.2
  invFun y := (⟨y - sectionAt 0 (project p b h y), by
    rw [AddMonoidHom.mem_ker,map_sub,project_section h (map_zero _),sub_self]⟩,project p b h y)
  left_inv := by
    rintro ⟨v,x⟩
    simp only [project_section h (AddMonoidHom.mem_ker.mp v.property)]
    refine Prod.ext (Subtype.ext ?_) rfl
    funext i
    simp [sectionAt]
  right_inv := by
    intro y
    funext i
    simp [sectionAt]

theorem fix_section (h : a ≤ c) (P : Domain p c b → Prop) :
    ∃ v, project p b h v = 0 ∧ pr P ≤ pr (fun x : Domain p a b => P (sectionAt v x)) := by
  let f := fun v : (project p b h).ker => pr (fun x : Domain p a b => P (sectionAt v.val x))
  obtain ⟨v,_,hv⟩ := exists_max_image univ f univ_nonempty
  refine ⟨v.val,v.property,?_⟩
  rw [← Completion.iso (bySection p b h) P]
  change pr (fun x : (project p b h).ker × Domain p a b =>
    P (sectionAt x.1.val x.2)) ≤ f v
  rw [pr_pair (fun (v : (project p b h).ker) x => P (sectionAt v.val x))]
  exact Law.avg_of_le _ fun w _ => hv w (mem_univ _)

#print axioms map_exact
#print axioms fix_section
end Cyclic.Orders.Agreement
end
