import OrdersBalanceDefs
import OrdersNetworkPairModel

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

namespace Rarity
open Pair

/- Splitting uses raw coordinate labels. Passing the leading coefficient
through the ordered chart is proved separately. -/
def base (L : Test (H G)) : Z d := fstVec G L.l
def side (L : Test (H G)) : Z d := diffVec G L.l

variable (L : Test (H G))

lemma base_support (i : Fin d) (hi : G.w i ≠ L.k) : base L i = 0 :=
  L.support _ (by rw [H_w,weight_key,wt];exact hi)

lemma side_support (i : Fin d) (hi : G.w i ≠ L.k+1) : side L i = 0 := by
  unfold side diffVec
  split
  · apply L.support
    rw [H_w,weight_key,wt]
    dsimp
    omega
  rfl

lemma labels_ne : base L ≠ 0 ∨ side L ≠ 0 := by
  by_contra! hz
  apply L.ne
  funext j
  revert j
  apply keys
  · exact fun i => congrFun hz.1 i
  intro i
  simpa only [side,diffVec,dif_pos i.property,Pi.zero_apply] using! congrFun hz.2 i.val

lemma raw_pairing (v : Vec (dim G)) :
    pairing L.l v = pairing (base L) (fstVec G v) +
      pairing (side L) (sndVec G v - fstVec G v) := by
  have he := Fintype.sum_equiv (order G).symm
    (fun i => (L.l (key G i):ℝ) * v (key G i)) (fun j => (L.l j:ℝ) * v j) (fun _ => rfl)
  rw [Fintype.sum_sum_type] at he
  rw [show pairing L.l v = _ from he.symm]
  congr 1
  change _ = ∑ i, (side L i:ℝ) * (sndVec G v - fstVec G v) i
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 2 ≤ G.w i)]
  have hz : (∑ i : {i // ¬2 ≤ G.w i}, (side L i.val:ℝ) *
      (sndVec G v - fstVec G v) i.val) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [side,diffVec,i.property]
  rw [hz,add_zero]
  apply sum_congr rfl
  intro i _
  simp only [side,diffVec,dif_pos i.property,Pi.sub_apply,second_up,add_sub_cancel_left]

lemma on_level {x : Vec (dim G)} (hx : (H G).level L.k x) :
    pairing L.l x = pairing (base L) ((left G).toFun x) +
      pairing (side L) ((right G).toFun x - (left G).toFun x) := by
  refine Eq.trans ?_ (raw_pairing L ((raw G).encode x))
  unfold pairing
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  apply sum_congr rfl
  intro i _
  by_cases hi : (H G).w i = L.k
  · have ha : (raw G).Agree L.k x 0 := hx
    have he := (raw G).encode_diff ha i hi.le
    simp only [Raw.encode_zero,Pi.zero_apply,sub_zero] at he
    rw [he]
  simp [L.support i hi]

lemma hom_comm {e : ℕ} {J : Model e} (φ : G.Hom J) (x y : Vec d) :
    φ.toFun (G.comm x y) = J.comm (φ.toFun x) (φ.toFun y) := by
  rw [Model.comm,Model.comm,φ.mul,φ.mul,φ.inv,φ.mul]

lemma kills_axes {i j : Fin (dim G)} (hij : (H G).w i + (H G).w j = L.k) :
    pairing (base L) (G.comm ((left G).toFun (axis i 1)) ((left G).toFun (axis j 1))) +
    pairing (side L) (G.comm ((right G).toFun (axis i 1)) ((right G).toFun (axis j 1)) -
      G.comm ((left G).toFun (axis i 1)) ((left G).toFun (axis j 1))) = 0 := by
  have hp := (H G).level_comm ((H G).axis_level i 1) ((H G).axis_level j 1)
  rw [hij] at hp
  simpa only [on_level L hp,hom_comm] using L.kills _ _ hij

lemma base_kills (i j : Fin d) (hij : G.w i + G.w j = L.k) :
    pairing (base L) (G.comm (axis i 1) (axis j 1)) = 0 := by
  have h := kills_axes L (i := key G (.inl i)) (j := key G (.inl j))
    (by rw [H_w,weight_key,weight_key,wt,wt]; exact hij)
  simpa only [left,right,Raw.encode_axis,fst_axis₁,snd_axis₁,sub_self,map_zero,add_zero] using h

lemma side_kills (hk : 2 ≤ L.k) (i j : Fin d) (hij : G.w i + G.w j = L.k+1) :
    pairing (side L) (G.comm (axis i 1) (axis j 1)) = 0 := by
  by_cases hi : 2 ≤ G.w i
  · have h := kills_axes L (i := key G (.inr ⟨i,hi⟩)) (j := key G (.inl j))
      (by rw [H_w,weight_key,weight_key,wt,wt]; dsimp; omega)
    have he : G.comm 0 (axis j 1) = 0 := by rw [Model.comm,G.mul_zero,G.zero_mul,G.mul_inv]
    simpa only [left,right,Raw.encode_axis,fst_axis₂,snd_axis₂,fst_axis₁,snd_axis₁,
      he,sub_zero,map_zero,zero_add] using h
  have hj : 2 ≤ G.w j := by omega
  have h := kills_axes L (i := key G (.inl i)) (j := key G (.inr ⟨j,hj⟩))
    (by rw [H_w,weight_key,weight_key,wt,wt]; dsimp; omega)
  have he : G.comm (axis i 1) 0 = 0 := by rw [Model.comm,G.mul_zero,G.zero_mul,G.mul_inv]
  simpa only [left,right,Raw.encode_axis,fst_axis₂,snd_axis₂,fst_axis₁,snd_axis₁,
    he,sub_zero,map_zero,zero_add] using h

def baseTest (hne : base L ≠ 0) : Test G where
  k := L.k
  pos := L.pos
  le := L.le
  l := base L
  ne := hne
  support := base_support L
  kills := base_kills L

lemma side_le (hne : side L ≠ 0) : L.k + 1 ≤ G.step := by
  by_contra! hn
  exact hne (funext fun i => side_support L i ((G.degree i).trans_lt hn).ne)

def sideTest (hne : side L ≠ 0) (hk : 2 ≤ L.k) : Test G where
  k := L.k+1
  pos := Nat.succ_pos _
  le := side_le L hne
  l := side L
  ne := hne
  support := side_support L
  kills := side_kills L hk

#print axioms on_level
#print axioms baseTest
#print axioms sideTest
end Rarity

end Cyclic.Orders.Nil.Balance
end
