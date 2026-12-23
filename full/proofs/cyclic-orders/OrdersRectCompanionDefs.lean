import OrdersDefs

/-! Grids in finite groups and their integer-valued inverses.
The inverse is defined as zero outside the embedded set. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical
set_option autoImplicit false

abbrev Grid (n S : ℕ) := Fin n → Fin S

structure GridEmbedding (n S : ℕ) (H : Type) [AddCommGroup H] where
  emb : Grid n S ↪ H
  quad : ∀ x y z w, emb x + emb y = emb z + emb w → ∀ i,
    ((x i).val : ℤ) + (y i).val = (z i).val + (w i).val

namespace GridEmbedding
variable {n S : ℕ} {H : Type} [AddCommGroup H] (g : GridEmbedding n S H)

def A (x : H) := ∃ y, g.emb y = x

def digits : H → Fin n → ℕ :=
  Function.extend g.emb (fun y i => (y i).val) (fun _ => 0)

lemma mem (y : Grid n S) : g.A (g.emb y) := ⟨y,rfl⟩

@[simp] lemma digits_emb (y : Grid n S) (i : Fin n) :
    g.digits (g.emb y) i = (y i).val :=
  congrFun (g.emb.injective.extend_apply (fun y i => (y i).val) (fun _ => 0) y) i

lemma digits_out {x : H} (h : ¬g.A x) : g.digits x = 0 :=
  Function.extend_apply' _ _ _ h

lemma inj {x y : H} (hx : g.A x) (hy : g.A y) (e : g.digits x = g.digits y) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  apply congrArg g.emb
  funext i
  exact Fin.ext (by simpa only [digits_emb] using congrFun e i)

lemma bound {x : H} (hx : g.A x) (i : Fin n) : g.digits x i < S := by
  obtain ⟨a,rfl⟩ := hx
  rw [digits_emb]
  exact (a i).isLt

lemma quad_at (x y z w : H) (hx : g.A x) (hy : g.A y) (hz : g.A z) (hw : g.A w)
    (e : x+y=z+w) (i : Fin n) :
    (g.digits x i : ℤ) + g.digits y i = g.digits z i + g.digits w i := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  obtain ⟨d,rfl⟩ := hw
  simpa only [digits_emb] using g.quad a b c d e i

lemma quad_A (x y z w : H) (hx : g.A x) (hy : g.A y) (hz : g.A z) (hw : g.A w)
    (e : x+y=z+w) :
    (fun i => (g.digits x i:ℤ)) + (fun i => (g.digits y i:ℤ)) =
    (fun i => (g.digits z i:ℤ)) + (fun i => (g.digits w i:ℤ)) :=
  funext (g.quad_at x y z w hx hy hz hw e)

variable [Fintype H]
lemma card : (univ.filter g.A).card = S^n := by
  have he : univ.filter g.A = univ.map g.emb := by
    ext x
    simp [A]
  rw [he,card_map,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

lemma pr_A : Cube.pr g.A = (S : ℝ)^n / (Fintype.card H : ℝ) := by
  rw [Cube.pr_num,Counting.num,g.card,Nat.cast_pow]
  rfl

#print axioms quad_A
#print axioms card
#print axioms pr_A
end GridEmbedding
end Cyclic.Orders.Companion
end
