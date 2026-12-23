import OrdersMomentsLinearize

/-! The homogeneous symbol in ordered tensor slots. Testing a tensor
uses only signed sums of the original input coordinates. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
variable {e n L M : ℕ} {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H]
  {F D : Finset (H → ℝ)}

def dir (i : I) : I → ℤ := fun j => if j = i then 1 else 0
def axes (I : Type) [Fintype I] [DecidableEq I] := univ.image (dir (I := I))

def lin (p : I → ℤ) (x : I → H) := ∑ j, p j • x j

def readLin (x : I → H) : (I → ℤ) →+ H where
  toFun p := lin p x
  map_zero' := by simp [lin]
  map_add' := by intros; simp [lin,add_smul,sum_add_distrib]

def mapLin (p : I → ℤ) : (I → H) →+ H where
  toFun := lin p
  map_zero' := by simp [lin]
  map_add' := by intros; simp [lin,smul_add,sum_add_distrib]

lemma lin_dir (i : I) (x : I → H) : lin (dir i) x = x i := by
  simp [lin,dir,ite_smul]

lemma span_lin {S : Finset H} {x : I → H} {p : I → ℤ}
    (hp : Span (axes I) n p) {m : ℕ} (hx : ∀ i, Span S m (x i)) :
    Span S (n*m) (lin p x) := by
  apply hp.transfer (φ := readLin x)
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  change Span S m (lin (dir i) x)
  exact (lin_dir i x).symm ▸ hx i

def tensor (p : Fin e → I → ℤ) (r : Fin e → I) : ℤ := ∏ j, p j (r j)
def symbol (p : I → ℤ) (r : Fin e → I) : ℤ := tensor (fun _ => p) r

def interpolate (B : (Fin e → I) → ℝ) (p : Fin e → I → ℤ) :=
  ∑ r, tensor p r • B r

omit [Fintype I] [DecidableEq I] in
lemma tensor_add (p : Fin e → I → ℤ) (i : Fin e) (a b : I → ℤ) (r : Fin e → I) :
    tensor (Function.update p i (a+b)) r =
      tensor (Function.update p i a) r + tensor (Function.update p i b) r := by
  have he (x : I → ℤ) : tensor (Function.update p i x) r =
      (∏ j ∈ univ.erase i, p j (r j)) * x (r i) := by
    rw [tensor,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
    exact congrArg (· * x (r i)) (prod_congr rfl fun j hj =>
      congrFun (Function.update_of_ne (mem_erase.mp hj).1 _ _) _)
  rw [he,he,he,Pi.add_apply,mul_add]

omit [DecidableEq I] in
lemma interp_add (B : (Fin e → I) → ℝ) (p : Fin e → I → ℤ) (i : Fin e) (a b : I → ℤ) :
    interpolate B (Function.update p i (a+b)) =
      interpolate B (Function.update p i a) + interpolate B (Function.update p i b) := by
  simp only [interpolate,tensor_add,add_smul,sum_add_distrib]

lemma interp_atom (B : (Fin e → I) → ℝ) (q : Fin e → I) :
    interpolate B (fun j => dir (q j)) = B q := by
  rw [interpolate,sum_eq_single_of_mem q (mem_univ q)]
  · simp [tensor,dir]
  · intro r _ hr
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
    have he : tensor (fun j => dir (q j)) r = 0 :=
      prod_eq_zero (mem_univ j) (if_neg hj)
    rw [he,zero_smul]

def gap (f : H → ℝ) (x : I → H) (p : Fin e → I → ℤ) :=
  pol f (fun i => lin (p i) x) - interpolate (fun r => pol f (x ∘ r)) p

omit [DecidableEq I] in
lemma gap_zero (f : H → ℝ) (x : I → H) : Moments.vanishes (gap (e := e) f x) := by
  intro m i hi
  have hz (r : Fin e → I) : tensor m r = 0 := prod_eq_zero (mem_univ i) (by simp [hi])
  rw [gap,pol_zero f _ i (by simp [lin,hi])]
  simp [interpolate,hz]

lemma gap_atom (f : H → ℝ) (x : I → H) (m : Fin e → I → ℤ) (hm : ∀ i, m i ∈ axes I) :
    gap f x m = 0 := by
  choose q _ hq using fun i => mem_image.mp (hm i)
  have he : m = fun i => dir (q i) := funext fun i => (hq i).symm
  rw [he,gap,interp_atom]
  simp [lin_dir,Function.comp_def]

lemma Controls.expansion {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F)
    {S : Finset H} {x : I → H} (hx : ∀ i, Span S 1 (x i))
    (hn : 1 ≤ n) (hL : (e+1)*n ≤ 2^L) {p : Fin e → I → ℤ}
    (hp : ∀ j, Span (axes I) n (p j)) :
    N (e-1) (extensionSize n e + M) D S (gap f x p) := by
  apply allowance_out _ (Propagate.le_two _)
  apply extend_agreement _ _ _ hn (gap_zero f x) (gap_atom f x) _ _ hp
  intro m hm i a b ha hb
  have hu (z : I → ℤ) : (fun j => lin (Function.update m i z j) x) =
      Function.update (fun j => lin (m j) x) i (lin z x) := by
    ext j
    by_cases h : j = i <;> simp [h]
  have he : lin (a+b) x = lin a x + lin b x := (readLin x).map_add _ _
  unfold gap
  rw [interp_add,hu,hu,hu,he]
  have hh (z : I → ℤ) (hz : Span (axes I) n z) : Span S n (lin z x) := by
    simpa only [mul_one] using span_lin hz hx
  have h := hc.pol_additive hf hL (m := fun j => lin (m j) x)
    (fun j => hh _ (hm j)) i (hh _ ha) (hh _ hb)
  rw [allowance_one]
  convert h using 1
  abel

end Reduce
#print axioms Reduce.Controls.expansion
end Cyclic.Orders.Agreement
end
