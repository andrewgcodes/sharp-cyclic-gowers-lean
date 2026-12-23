import OrdersNetworkPairCross

/-! The real paired group. Multiplication is componentwise on pairs
having equal first layer. All slot axes map to one-parameter subgroups
and the raw integer lattice is precisely the set of integral pairs. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

def op (u v : Vec (dim G)) : Vec (dim G) :=
  rawPack G (G.mul (fstVec G u) (fstVec G v)) (G.mul (sndVec G u) (sndVec G v))

lemma fst_op (u v : Vec (dim G)) :
    fstVec G (op G u v) = G.mul (fstVec G u) (fstVec G v) := first_pack G _ _

lemma snd_op (u v : Vec (dim G)) :
    sndVec G (op G u v) = G.mul (sndVec G u) (sndVec G v) :=
  second_pack G (G.mul_agree (agreement G u) (agreement G v))

lemma assoc (x y z : Vec (dim G)) : op G (op G x y) z = op G x (op G y z) := by
  apply both_injective G <;> simp only [fst_op,snd_op,G.assoc]

lemma fst_axis₁ (i : Fin d) (s : ℝ) :
    fstVec G (axis (key G (.inl i)) s) = axis i s := by
  funext j
  simp [fstVec,axis,key]

lemma fst_axis₂ (i : Up G) (s : ℝ) :
    fstVec G (axis (key G (.inr i)) s) = 0 := by
  funext j
  simp [fstVec,axis,key]

lemma snd_axis₁ (i : Fin d) (s : ℝ) :
    sndVec G (axis (key G (.inl i)) s) = axis i s := by
  funext j
  by_cases hj : 2 ≤ G.w j <;> simp [sndVec,fstVec,diffVec,hj,axis,key]

lemma snd_axis₂ (i : Up G) (s : ℝ) :
    sndVec G (axis (key G (.inr i)) s) = axis i.val s := by
  funext j
  by_cases hj : 2 ≤ G.w j
  · simp [sndVec,fstVec,diffVec,hj,axis,key,Subtype.ext_iff]
  have h : j ≠ i.val := fun he => hj (he.symm ▸ i.property)
  simp [sndVec,fstVec,diffVec,hj,axis,key,h]

lemma axis_add (j : Fin (dim G)) (s t : ℝ) :
    op G (axis j s) (axis j t) = axis j (s+t) := by
  revert j
  apply keys
  · intro i
    apply both_injective G <;> simp only [fst_op,snd_op,fst_axis₁,snd_axis₁,G.mul_axis]
  · intro i
    apply both_injective G <;> simp only [fst_op,snd_op,fst_axis₂,snd_axis₂,G.mul_axis,G.mul_zero]

lemma op_law (j : Fin (dim G)) :
    Cross (weight G) (weight G j) (fun x y => op G x y j - (x j + y j)) := by
  revert j
  apply keys
  · intro i
    rw [weight_key,wt]
    simp only [op,pack_base]
    exact cross_left G (G.law i)
  · intro i
    rw [weight_key,wt]
    convert cross_diff G (G.law i.val) using 1
    funext x y
    simp only [op,pack_diff,second_up G x i,second_up G y i]
    ring

def raw : Raw (dim G) where
  step := G.step
  w := weight G
  positive := positive G
  degree := degree G
  sorted := sorted G
  mul := op G
  assoc := assoc G
  axis_add := axis_add G
  law := op_law G
  mul_integral hx hy := integral_pack G
    (G.mul_integral (integral_first G hx) (integral_first G hy))
    (G.mul_integral (integral_second G hx) (integral_second G hy))

def H := (raw G).model

@[simp] lemma H_step : (H G).step = G.step := rfl
lemma H_w : (H G).w = weight G := rfl

def pack (x y : Vec d) := (raw G).decode (rawPack G x y)

#print axioms raw
#print axioms H
end Cyclic.Orders.Nil.Pair
end
