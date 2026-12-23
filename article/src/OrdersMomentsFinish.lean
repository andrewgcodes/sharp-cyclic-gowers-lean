import OrdersMomentsReassemble

/-! The final rescaling is constant across inputs. Only after combining
the two lower lists do we divide by the signed factorial and pivot scale. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row Removal)
variable {k e d L M R B : ℕ} {H I : Type} [AddCommGroup H] [Fintype I]

def denominator (e b : ℕ) : ℝ := ((coeff e : ℝ) * b)⁻¹

lemma divide (e b : ℕ) (hb : 0 < b) (x y z : ℝ) :
    x - (b:ℝ)⁻¹ * z =
      denominator e b * (((coeff e):ℝ) * ((b:ℝ) * x - y) + (coeff e • y - coeff e • z)) := by
  have hc : (coeff e : ℝ) ≠ 0 := by exact_mod_cast coeff_ne e
  have hn : (b:ℝ) ≠ 0 := by positivity
  unfold denominator
  rw [zsmul_eq_mul,zsmul_eq_mul]
  field_simp
  ring

lemma finish_single {W : Set (Row d)} (P : Removal e B W)
    {F : Fin d → H → ℝ} {D K : Finset (H → ℝ)}
    (hf : Prepared e (e+k+1) M F D)
    (hk : ∀ i, Local (e-1) e R K (pairFn (P.basis i).1 F))
    {p : I → Var k → ℤ} {a : I → Row d}
    (ha : Bounded p (P.L ∘ a) e L)
    (hcoeff : ∀ j i, |P.coeff (a j) i| ≤ (2:ℤ)^L)
    {w : Params k H → Word k → Row d} (hw : ∀ c t j, |w c t j| ≤ (2:ℤ)^L)
    (hi : Fintype.card I ≤ L) (hd : d ≤ L) (c : Params k H)
    (ht : series (e := e) vertex (w c) = series p (P.L ∘ a)) :
    N (e-1) (finishBits e k R M L) (scaledList (denominator e P.D) (K ∪ D)) (points c)
      (expression p a F (tuple c) -
        topValue (fun j x => (P.D : ℝ)⁻¹ * F j x) (fun j q t => w q t j) c) := by
  rw [vertex_sum,divide e P.D P.positive _ (expression p (P.L ∘ a) F (tuple c)) _]
  have h₁ := projected_gap P (a := a) ha.1 hcoeff hk c
  have h₂ := eval_compare hf ha (hw c) ht hi hd c
  have h₃ : |coeff e| ≤ (2:ℤ)^(coeff e).natAbs := by
    simpa using (Nat.cast_le (α := ℤ)).mpr (Propagate.le_two (coeff e).natAbs)
  let m := evalSize (e+k+1) e M L L (L+2^k) + (L+(L+(L+R))) + (coeff e).natAbs + 1
  have hy := (h₁.zsmul h₃).weaken le_rfl (show _ ≤ m by unfold m;omega)
    (subset_union_left (s₂ := D)) (Subset.refl _)
  have hz := h₂.weaken le_rfl (show _ ≤ m by unfold m;omega)
    (subset_union_right (s₁ := K)) (Subset.refl _)
  exact scaled_N (hy.add hz) _

def topSize (e k L : ℕ) := L + projectBits e k e L +
  vertexBits k e e L (projectBits e k e L)

def totalSize (e k R M L : ℕ) :=
  topSize e k L + (R+M) + finishBits e k R M (topSize e k L)

theorem size_rate (e k r m : ℕ) :
    Propagate.Rate (fun L => totalSize e k (L^r) (L^m) L) := by
  let a := Propagate.Rate.self
  have hw : Propagate.Rate (weakBits e k e) :=
    ((a.add (a.add a)).add (.const _)).add a
  have hp : Propagate.Rate (projectBits e k e) :=
    ((((Propagate.Rate.const 0).add hw).add
      (((hw.add (.const e)).add (.const 2)).pow 5)).add hw)
  have ht : Propagate.Rate (topSize e k) := (a.add hp).add
    ((Propagate.Rate.const (1+k+k)).add ((a.add (.const (e^e))).add hp))
  have he : Propagate.Rate (fun L => evalSize (e+k+1) e (L^m) (topSize e k L)
      (topSize e k L) (topSize e k L + 2^k)) :=
    (ht.add (.const _)).add (ht.add (ht.add (((Propagate.Rate.const _).add (a.pow m)).add (.const 1))))
  exact (ht.add ((a.pow r).add (a.pow m))).add
    (((he.add (ht.add (ht.add (ht.add (a.pow r))))).add (.const _)).add (.const 2))

end Reduce
#print axioms Reduce.finish_single
#print axioms Reduce.size_rate
end Cyclic.Orders.Agreement
end
