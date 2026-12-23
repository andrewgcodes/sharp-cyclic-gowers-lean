import SharpShortThickModes
import SharpTorus

/-! The auxiliary Fourier signal on the genuine product torus.
Counting measure is used on frequency labels, and the torus measure
on the last block of coordinates is its Fourier dual. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate ENNReal
set_option autoImplicit false

variable {d m n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
variable {S : Finset (Z m)}

def fst {A : Type} (d m : ℕ) (x : Fin (d+m) → A) : Fin d → A := fun i => x (i.castAdd m)
def snd {A : Type} (d m : ℕ) (x : Fin (d+m) → A) : Fin m → A := fun i => x (i.natAdd d)

@[simp] lemma fst_pair (a : Torus d) (v : Torus m) : fst d m (pair d m (a,v)) = a :=
  funext fun i => Fin.append_left a v i
@[simp] lemma snd_pair (a : Torus d) (v : Torus m) : snd d m (pair d m (a,v)) = v :=
  funext fun i => Fin.append_right a v i

lemma pair_split (x : Torus (d+m)) : pair d m (fst d m x,snd d m x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pair,Fin.append_left]; rfl
  · rw [pair,Fin.append_right]; rfl

lemma pair_char (a : Torus d) (v : Torus m) (l : Z (d+m)) :
    mFourier l (pair d m (a,v)) = mFourier (fst d m l) a * mFourier (snd d m l) v := by
  simp only [mFourier,ContinuousMap.coe_mk,pair]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,fst,snd]

lemma pair_vertex (x : CubeArgs 3 d) (y : CubeArgs 3 m) (w : Vtx) :
    Gowers.vertex (combine (pair d m) (x,y)).1 (combine (pair d m) (x,y)).2 w =
      pair d m (Gowers.vertex x.1 x.2 w,Gowers.vertex y.1 y.2 w) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Gowers.vertex,combine,pair,Pi.add_apply,Finset.sum_apply,
      Fin.append_left,Fin.append_right]

def signal (D : Set (Ext M)) (S : Finset (Z m)) (x : Torus (d+m)) :=
  ∑ l : S, if Ext.mk M (fst d m x) l.val ∈ D then mFourier l.val (snd d m x) else 0

lemma signal_measurable (hD : MeasurableSet D) (S : Finset (Z m)) :
    Measurable (signal D S) := by
  have hl : Measurable (fst d m : Torus (d+m) → Torus d) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hr : Measurable (snd d m : Torus (d+m) → Torus m) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  apply Finset.measurable_sum
  intro l _
  exact Measurable.ite ((Ext.mk_meas hl measurable_const) hD)
    ((mFourier l.val).continuous.measurable.comp hr) measurable_const

def Supported (D : Set (Ext M)) (S : Finset (Z m)) : Prop :=
  ∀ x ∈ D, x.label ∈ S

lemma labelSet (h : Supported D S) (a : Torus d) :
    Labels D a = ↑(S.filter fun l => Ext.mk M a l ∈ D) := by
  ext l
  rw [Finset.mem_coe,Finset.mem_filter]
  exact ⟨fun hl => ⟨h _ hl,hl⟩,fun hl => hl.2⟩

lemma labelSet_card (h : Supported D S) (hs : Size n D) (a : Torus d) :
    (S.filter fun l => Ext.mk M a l ∈ D).card ≤ 2^n := by
  have ht := hs a
  rw [labelSet h,Set.ncard_coe_finset] at ht
  exact ht

lemma signal_filter (D : Set (Ext M)) (S : Finset (Z m)) (x : Torus (d+m)) :
    signal D S x =
      ∑ l ∈ S.filter (fun l => Ext.mk M (fst d m x) l ∈ D), mFourier l (snd d m x) := by
  rw [sum_filter,signal,univ_eq_attach]
  exact sum_attach S (fun l => if Ext.mk M (fst d m x) l ∈ D then mFourier l (snd d m x) else 0)

lemma signal_bound (h : Supported D S) (hs : Size n D) (x : Torus (d+m)) :
    ‖signal D S x‖ ≤ (2:ℝ)^n := by
  rw [signal_filter]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => ((mFourier i).norm_coe_le_norm _).trans_eq mFourier_norm)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast labelSet_card h hs _

lemma projected_rank (W : Finset (Z (d+m))) : rank (W.image (fst d m)) ≤ rank W := by
  let f := LinearMap.funLeft ℚ ℚ (Fin.castAdd m : Fin d → Fin (d+m))
  let V := Submodule.span ℚ (rat '' (W : Set (Z (d+m))))
  have he : Submodule.span ℚ (rat '' (↑(W.image (fst d m)) : Set (Z d))) = V.map f := by
    rw [Finset.coe_image,Set.image_image]
    unfold V
    rw [Submodule.map_span,Set.image_image]
    rfl
  rw [rank,he]
  exact Submodule.finrank_map_le _ _

#print axioms signal_bound
#print axioms projected_rank
end Cyclic.Sharp.Thick
end
