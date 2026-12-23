import OrdersCoordFactors

/-! Spanning in the original parameter space. The formula for the
half-sum is integral even when multiplication by two on H has a kernel. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} {H : Type} [AddCommGroup H]

def halfSum (x : Params d H) := x.2 + ∑ j, x.1 j

lemma z_sum (x : Params d H) : ∑ i, z x i = halfSum x + halfSum x := by
  rw [Fin.sum_univ_succ]
  simp only [z,Fin.cases_zero,Fin.cases_succ,halfSum]
  abel

lemma P_z_sum (x : Params d H) : ∑ i, P i (z x i) = x + P 0 (halfSum x) := by
  rw [Fin.sum_univ_succ]
  apply Prod.ext
  · funext j
    simp [Prod.fst_sum,P,z,Finset.sum_apply,Pi.single_apply]
  · simp [Prod.snd_sum,P,z,halfSum,add_assoc]

def double (a : Index d) (t : H) := P a t + P a t - P 0 t

theorem decomposition (a : Index d) (x : Params d H) :
    x = double a (halfSum x) + ∑ j, (P j (z x j) - P a (z x j)) := by
  have h : ∑ j, P a (z x j) = P a (∑ j, z x j) :=
    (map_sum (AddMonoidHom.mk' (P a) (P_add a)) (z x) univ).symm
  rw [sum_sub_distrib,P_z_sum,h,z_sum,P_add,double]
  abel

lemma dir_mem {K : AddSubgroup (Params d H)} {a b : Index d} {s : Bool}
    (h : line a b s ≤ K) (t : H) : dir a b s t ∈ K := h ⟨t,rfl⟩

lemma double_mem {K : AddSubgroup (Params d H)} {a b : Index d}
    (hp : line a b true ≤ K) (hm : line a b false ≤ K) (t : H) : double a t ∈ K := by
  have h := K.add_mem (dir_mem hp t) (dir_mem hm t)
  convert h using 1
  simp only [dir,double,if_true,Bool.false_eq_true,if_false]
  abel

lemma diff_mem {K : AddSubgroup (Params d H)} {a b : Index d}
    (hm : line a b false ≤ K) (t : H) : P b t - P a t ∈ K := by
  have h : P a t - P b t ∈ K := dir_mem hm t
  simpa only [neg_sub] using K.neg_mem h

lemma P_zero (a : Index d) : P a (0:H) = 0 := by
  cases a using Fin.cases <;> simp [P]

lemma decomp_mem {K : AddSubgroup (Params d H)} (a : Index d) (x : Params d H)
    (hw : ∀ t, double a t ∈ K)
    (he : ∀ j, z x j ≠ 0 → ∀ t, P j t - P a t ∈ K) : x ∈ K := by
  rw [decomposition a x]
  refine K.add_mem (hw _) (K.sum_mem (fun j _ => ?_))
  by_cases hj : z x j = 0
  · simp [hj,P_zero]
  exact he j hj _

lemma block_first (a b c : Index d) :
    block a b c ≤ (line a b true ⊔ line a b false ⊔ line a c true :
      AddSubgroup (Params d H)) := by
  let K := (line a b true ⊔ line a b false ⊔ line a c true : AddSubgroup (Params d H))
  have hp : line a b true ≤ K := le_sup_left.trans le_sup_left
  have hm : line a b false ≤ K := le_sup_right.trans le_sup_left
  have hc : line a c true ≤ K := le_sup_right
  have hd := double_mem hp hm
  intro x hx
  refine decomp_mem (K := K) a x hd (fun j hj t => ?_)
  by_cases hja : j = a
  · simp [hja]
  by_cases hjb : j = b
  · rw [hjb]
    exact diff_mem hm t
  have hjc : j = c := Classical.byContradiction fun h => hj (hx j hja hjb h)
  rw [hjc]
  have he := K.sub_mem (dir_mem hc t) (hd t)
  convert he using 1
  simp only [dir,double,if_true]
  abel

lemma block_second (a b c : Index d) :
    block a b c ≤ (line b c true ⊔ line b c false ⊔ line a c false :
      AddSubgroup (Params d H)) := by
  let K := (line b c true ⊔ line b c false ⊔ line a c false : AddSubgroup (Params d H))
  have hp : line b c true ≤ K := le_sup_left.trans le_sup_left
  have hm : line b c false ≤ K := le_sup_right.trans le_sup_left
  have ha : line a c false ≤ K := le_sup_right
  intro x hx
  refine decomp_mem (K := K) b x (double_mem hp hm) (fun j hj t => ?_)
  by_cases hjb : j = b
  · simp [hjb]
  by_cases hjc : j = c
  · rw [hjc]
    exact diff_mem hm t
  have hja : j = a := Classical.byContradiction fun h => hj (hx j h hjb hjc)
  rw [hja]
  have he := K.add_mem (dir_mem ha t) (diff_mem hm t)
  simpa only [dir,Bool.false_eq_true,if_false,sub_add_sub_cancel] using he

theorem all_span (hd : 2 ≤ d+1) (K : AddSubgroup (Params d H))
    (h : ∀ a b : Index d, b ≠ a → ∀ s : Bool, line a b s ≤ K) : ⊤ ≤ K := by
  let b : Index d := ⟨1,hd⟩
  have hb : b ≠ 0 := by intro he; exact Nat.one_ne_zero (congrArg Fin.val he)
  intro x _
  refine decomp_mem 0 x (double_mem (h 0 b hb true) (h 0 b hb false)) (fun j _ t => ?_)
  by_cases hj : j = 0
  · simp [hj]
  exact diff_mem (h 0 j hj false) t

#print axioms decomposition
#print axioms block_first
#print axioms block_second
#print axioms all_span
end Cyclic.Orders.Root
