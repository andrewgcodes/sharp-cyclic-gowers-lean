import OrdersProbeRelation
import OrdersPilotPool

/-! Track a finite pool by its word count and its generators.
In a union the word cost stays fixed, and the logarithmic
counts and the ranks add. No support is needed for zero weights. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {p r n l : ℕ} [NeZero p] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Menu (eval cost)
open Denom.Exact (IBox)
variable {G : Type} [AddCommGroup G] {a b d e k m : ℕ}

def Controlled (S : Finset G) (a b n d : ℕ) :=
  (∃ T : Finset G, T.card ≤ 2^a ∧
    ∀ {J : Type} [Fintype J] (v : J → G) (w : J → ℤ),
      (∀ i, w i ≠ 0 → v i ∈ S) → cost w ≤ 2^b → eval v w ∈ T) ∧
  ∃ U : Fin d → G, ∀ g ∈ S, IBox n U g

lemma collected {S : Finset G} {J : Type} [Fintype J] {v : J → G} {w : J → ℤ}
    (h : ∀ i, w i ≠ 0 → v i ∈ S) (hw : cost w ≤ 2^b) :
    Pool.Inside S (2^b) (eval v w) := by
  let T := univ.filter (fun i => w i ≠ 0)
  let f := T.equivFin.symm
  refine ⟨T.card,v ∘ Subtype.val ∘ f,w ∘ Subtype.val ∘ f,fun i =>
    h _ (mem_filter.mp (f i).property).2,?_,?_⟩
  · change ∑ i, (w (f i).val).natAbs ≤ _
    rw [f.sum_comp (fun i : T => (w i.val).natAbs),univ_eq_attach,sum_attach T (fun i => (w i).natAbs)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)).trans hw
  change _ = ∑ i, w (f i).val • v (f i).val
  rw [f.sum_comp (fun i : T => w i.val • v i.val),univ_eq_attach,sum_attach T (fun i => w i • v i)]
  exact (sum_subset (subset_univ T) (fun i hi hn => by
    have h₀ : w i = 0 := by by_contra h'; exact hn (mem_filter.mpr ⟨hi,h'⟩)
    rw [h₀,zero_smul])).symm

theorem control {I : Type} {P : I → Fin k → G}
    {Z : Pilot.PoolData k n a b P} (hZ : Z.SmallSet) (hd : Z.m ≤ d) :
    Controlled Z.S (2*a) b n d := by
  obtain ⟨U,hU⟩ := Menu.pad Z.U hd
  refine ⟨⟨Z.T,?_,fun v w h hw => hZ.2.1 _ (collected h hw)⟩,U,fun g hg => hU (hZ.2.2 _ hg)⟩
  have he := hZ.1.trans (Pool.height a)
  rw [← pow_mul] at he
  exact_mod_cast he

lemma Controlled.union {S T : Finset G} (hs : Controlled S a b n d) (ht : Controlled T l b n e) :
    Controlled (S ∪ T) (a+l) b n (d+e) := by
  obtain ⟨⟨X,hX,hx⟩,P,hP⟩ := hs
  obtain ⟨⟨Y,hY,hy⟩,Q,hQ⟩ := ht
  refine ⟨⟨X+Y,card_add_le.trans (by rw [pow_add];exact Nat.mul_le_mul hX hY),?_⟩,
    Fin.append P Q,?_⟩
  · intro J _ f w h hw
    let u := fun j => if f j ∈ S then w j else 0
    let v := fun j => if f j ∈ S then 0 else w j
    have hu : cost u ≤ cost w := sum_le_sum fun i _ => by unfold u;split <;> simp
    have hv : cost v ≤ cost w := sum_le_sum fun i _ => by unfold v;split <;> simp
    have H₁ := hx f u (fun i hi => by by_contra H; simp [u,H] at hi) (hu.trans hw)
    have H₂ := hy f v (fun i hi => by
      by_cases H : f i ∈ S
      · simp [v,H] at hi
      exact (mem_union.mp (h i (by simpa [v,H] using hi))).resolve_left H) (hv.trans hw)
    refine mem_add.mpr ⟨_,H₁,_,H₂,?_⟩
    rw [eval,eval,eval,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold u v;split <;> simp
  intro g hg
  rcases mem_union.mp hg with h|h
  · exact Menu.includes_left P Q (hP _ h)
  exact Menu.includes_right P Q (hQ _ h)

#print axioms control
#print axioms Controlled.union
end Cyclic.Orders.Joint.Probe
end
