import OrdersLayersFlagPolarization
import GowersCore

/-! Splitting off the new edge from the full polarization proves
affineness for an arbitrary base, before imposing any symmetry. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

def delta (f : E → ℝ) (h : Fin r → E) (x : E) : ℝ :=
  ∑ w : Word r, sign w * f (Gowers.vertex h x w)

lemma sign_succ (w : Word r) :
    sign (w.map (Fin.succEmb r)) = -sign w := by
  have hw : w.card ≤ r := by simpa using card_le_univ w
  rw [sign,card_map,sign,show r+1-w.card = r-w.card+1 by omega,pow_succ,mul_neg_one]

lemma sign_succ_insert (w : Word r) :
    sign (insert 0 (w.map (Fin.succEmb r))) = sign w := by
  rw [sign_insert (Gowers.zero_notMem_succ _),sign_succ,neg_neg]

omit [Module ℝ E] in
theorem delta_cons (f : E → ℝ) (h : Fin r → E) (a x : E) :
    delta f (Fin.cons a h) x = delta f h (x+a) - delta f h x := by
  have he : (univ : Word (r+1)) = insert 0 (univ.map (Fin.succEmb r)) := by
    rw [Fin.univ_succ,cons_eq_insert]; rfl
  unfold delta
  rw [← powerset_univ,he,sum_powerset_insert (Gowers.zero_notMem_succ _),
    Gowers.succ_powerset,sum_map,sum_map]
  have hem (w : Word r) : (mapEmbedding (Fin.succEmb r)).toEmbedding w = w.map (Fin.succEmb r) := rfl
  simp only [hem,Gowers.vertex_cons,Gowers.vertex_cons_insert,sign_succ_insert,sign_succ,
    neg_mul,sum_neg_distrib]
  abel

def slotLinear (P : Form (r+1) E) (h : Fin r → E) (σ : Equiv.Perm (Fin (r+1))) :
    E →ₗ[ℝ] ℝ where
  toFun x := ((P.domDomCongr σ).curryLeft x) h
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

def linearPart (P : Form (r+1) E) (h : Fin r → E) : E →ₗ[ℝ] ℝ :=
  ∑ σ : Equiv.Perm (Fin (r+1)), slotLinear P h σ

theorem linearPart_eq (P : Form (r+1) E) (h : Fin r → E) (x : E) :
    linearPart P h x = ∑ σ : Equiv.Perm (Fin (r+1)), P (Fin.cons x h ∘ σ) := by
  rw [linearPart,LinearMap.sum_apply]
  rfl

theorem affine (P : Form (r+1) E) (h : Fin r → E) (x : E) :
    delta (fun z => P (fun _ => z)) h x =
      delta (fun z => P (fun _ => z)) h 0 + linearPart P h x := by
  let f := fun z => P (fun _ => z)
  have hh : delta f (Fin.cons x h) 0 = linearPart P h x := by
    rw [linearPart_eq,← polarize]
    simp only [delta,f,Gowers.vertex,zero_add]
  rw [delta_cons,zero_add] at hh
  exact (sub_eq_iff_eq_add'.mp hh)

#print axioms delta_cons
#print axioms affine
end Cyclic.Orders.Flag.Primitive
end
