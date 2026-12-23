import OrdersShortAgreementN

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate
def delta (f : H → ℝ) (t : Fin k → H) (x : H) := alt (fun w => f (slot w (t,x)))

lemma delta_zero (f : H → ℝ) (t : Fin 0 → H) (x : H) : delta f t x = f x := by
  simp [delta,alt,show (default : Word 0) = ∅ from Subsingleton.elim _ _,
    slot]

lemma delta_cons (f : H → ℝ) (t : Fin k → H) (x a : H) :
    delta f (Fin.cons a t) x = delta f t x - delta f t (x+a) := by
  have he : (univ : Finset (Fin (k+1))) = insert 0 (univ.map (Fin.succEmb k)) := by
    rw [Fin.univ_succ, cons_eq_insert];rfl
  unfold delta alt slot
  rw [← powerset_univ,he,sum_powerset_insert (Gowers.zero_notMem_succ _),
    Gowers.succ_powerset,sum_map,sum_map]
  have hem (w : Word k) : (mapEmbedding (Fin.succEmb k)).toEmbedding w = w.map (Fin.succEmb k) := rfl
  simp only [hem,Gowers.vertex_cons,
    Gowers.vertex_cons_insert,card_insert_of_notMem (Gowers.zero_notMem_succ _),
    card_map,pow_succ,mul_neg_one,neg_smul,sum_neg_distrib,sub_eq_add_neg]

lemma delta_shift (f : H → ℝ) (t : Fin k → H) (x a : H) :
    delta (fun y => f y - f (y+a)) t x = delta f (Fin.cons a t) x := by
  rw [delta_cons]
  have he (w : Word k) : slot w (t,x) + a = slot w (t,x+a) := by
    simp [slot,Gowers.vertex,add_right_comm]
  simp only [delta,alt,smul_sub,he,sum_sub_distrib]

lemma delta_add (f g : H → ℝ) (t : Fin k → H) (x : H) :
    delta (f+g) t x = delta f t x + delta g t x := by
  simp only [delta,alt,Pi.add_apply,smul_add,sum_add_distrib]

lemma delta_sub (f g : H → ℝ) (t : Fin k → H) (x : H) :
    delta (f-g) t x = delta f t x - delta g t x := by
  simp only [delta,alt,Pi.sub_apply,smul_sub,sum_sub_distrib]

lemma delta_const (z : ℝ) (t : Fin (k+1) → H) (x : H) :
    delta (fun _ => z) t x = 0 := by
  rw [← Fin.cons_self_tail t,delta_cons]
  exact sub_self _

def diffHom (t : Fin k → H) (x : H) : (H → ℝ) →+ ℝ where
  toFun f := delta f t x
  map_zero' := by simp [delta,alt]
  map_add' f g := delta_add f g t x

lemma signed_sum {F : Finset (H → ℝ)} {S : Finset H} {g : Word k → ℝ}
    (h : ∀ w, N e L F S (g w)) : N e (k+L) F S (alt g) := by
  unfold alt
  apply N.sum (by simp [Word] : (univ : Finset (Word k)).card ≤ 2^k)
  intro w _
  have he : |(-1:ℤ)^w.card| ≤ (2:ℤ)^0 := by rw [abs_pow];simp
  simpa [zsmul_eq_mul] using (h w).zsmul he

lemma slot_span {S : Finset H} {x : H} {t : Fin k → H}
    (hx : Span S n x) (ht : ∀ i, Span S m (t i)) (w : Word k) :
    Span S (n+k*m) (slot w (t,x)) := by
  have hs := Span.sum (s := w) (fun i _ => ht i)
  exact hx.add (hs.mono (Nat.mul_le_mul_right _ (by simpa using card_le_univ w)))

lemma telescope {S : Finset H} {U : Finset X} {f : H → X} {x : H}
    (hx : Span S n x)
    (h : ∀ z, Span S n z → ∀ a ∈ letters S, Span U m (f z - f (z+a))) :
    Span U (n*m) (f 0 - f x) := by
  induction n generalizing x with
  | zero =>
    have h₀ := mem_forms.mpr hx
    simp [forms] at h₀
    rw [h₀,sub_self];exact .nil
  | succ n ih =>
    obtain ⟨⟨a,z⟩,hp,rfl⟩ := mem_image.mp (mem_forms.mpr hx)
    obtain ⟨ha,hz⟩ := mem_product.mp hp
    have hv := mem_forms.mp hz
    have h₁ := ih hv (fun w hw => h w (hw.mono (Nat.le_succ _)))
    have h₂ := h z (hv.mono (Nat.le_succ _)) a ha
    rw [Nat.succ_mul]
    simpa only [sub_add_sub_cancel,add_comm z a] using h₁.add h₂

end Propagate

end Cyclic.Orders.Agreement
end
