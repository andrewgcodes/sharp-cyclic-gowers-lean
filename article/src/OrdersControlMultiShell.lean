import OrdersControlMultiForm

/-! A positive lattice point of total degree k is the last vertex
of a k-cube whose other vertices have strictly smaller total degree. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}


def Shell (b k : ℕ) := {n : A b // wt n = k}

instance : Fintype (Shell b k) := by
  let e : Shell b k → Fin b → Fin (k+1) := fun n i =>
    ⟨n.val i, Nat.lt_succ_of_le ((single_le_sum (f := n.val) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans n.property.le)⟩
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  exact Fintype.ofInjective e hi

lemma last_vertex (n : Shell b k) :
    ∃ h : Fin k → I b, affine 0 h univ = intOf n.val ∧
      ∀ t, ∃ c : A b, wt c = t.card ∧ affine 0 h t = intOf c := by
  have hc : Fintype.card (Fin k) = Fintype.card (Σ i, Fin (n.val i)) := by
    simpa [Fintype.card_sigma,wt] using n.property.symm
  let e := Fintype.equivOfCardEq hc
  let h : Fin k → I b := fun r i => if (e r).1 = i then 1 else 0
  refine ⟨h,?_,fun t => ?_⟩
  · ext i
    change (affine 0 h univ) i = (n.val i : ℤ)
    simp only [affine,zero_add,Finset.sum_apply,h]
    rw [Fintype.sum_equiv e _ (fun r => if r.1 = i then (1:ℤ) else 0) (fun _ => rfl),
      Fintype.sum_sigma]
    rw [sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · simp
  · refine ⟨fun i => ∑ r ∈ t, if (e r).1 = i then 1 else 0, ?_, ?_⟩
    · rw [wt,sum_comm]
      simp
    ext i
    simp [affine,h,intOf,Finset.sum_apply]

lemma next_shell {p : I b → Vec d} (hp : G.Polynomial p) {q : Vec b → Vec d} (hq : Reg G q)
    (he : ∀ j : A b, wt j < k → G.EquivMod (q (atN j)) (p (intOf j))) (n : Shell b k) :
    ∃ y, G.level k y ∧ G.EquivMod (G.mul (q (atN n.val)) y) (p (intOf n.val)) := by
  obtain ⟨h,ht,hs⟩ := last_vertex n
  obtain ⟨c,hc,hcp⟩ := hp k 0 h
  have hd := (hq.cube 0 h).inv.mul hc
  have hi : ∀ t : Vertex k, t ≠ univ →
      integral (G.mul (G.inv (q (atZ (affine 0 h t)))) (c t)) := by
    intro t hne
    obtain ⟨j,hj,eh⟩ := hs t
    have hk : t.card < k := by
      simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ t,hne⟩)
    have ho : G.EquivMod (q (atZ (affine 0 h t))) (p (affine 0 h t)) := by
      rw [eh,atZ_int]
      exact he j (hj.trans_lt hk)
    exact ho.trans (hcp t).symm
  obtain ⟨y,hy,hy'⟩ := G.clear_low (hd.integral_last hi)
  have hfin := hy'.mul_left (q (atZ (affine 0 h univ)))
  rw [G.mul_inv_cancel] at hfin
  refine ⟨y,hy,?_⟩
  simpa only [ht,atZ_int] using hfin.trans (hcp univ)

lemma mon_shell (n : A b) (j : A b) (hj : wt j ≤ wt n) :
    Bin.mon n (atN j) = if n = j then 1 else 0 := by
  split
  · subst j; simp [Bin.mon,atN,Period.bin_nat]
  next h =>
    have he : ∃ i, j i < n i := by
      by_contra! hn
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact hj.not_gt (sum_lt_sum (fun i _ => hn i) ⟨i,mem_univ i,lt_of_le_of_ne (hn i) hi⟩)
    obtain ⟨i,hi⟩ := he
    exact prod_eq_zero (mem_univ i) (by simp [atN,Period.bin_nat,Nat.choose_eq_zero_of_lt hi])

end Cyclic.Orders.Agreement.Multi
end
