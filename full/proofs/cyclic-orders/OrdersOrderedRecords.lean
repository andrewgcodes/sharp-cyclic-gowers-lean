import OrdersOrderedAtom
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Counting
namespace Graph
variable {I J : Type} [Fintype I] [Fintype J] [AddCommGroup H] [AddCommGroup V]

theorem from_num {P : I → Prop} (h : 0 < num P) : ∃ i, P i := by
  unfold num at h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter P).card by exact_mod_cast h)
  exact ⟨i,(mem_filter.mp hi).2⟩

def step (C : Balls V) (X : I → V) (δ : ℝ) (d : V) :=
  δ ≤ num (fun u : I × I => C.near 16 (d - Balls.diff X X u))

def Rich (C : Balls V) (X : I → V) (δ : ℝ) : ℕ → V → Prop
  | 0, d => d = 0
  | n+1, d => ∃ x y, step C X δ x ∧ Rich C X δ n y ∧ d = x+y

variable {C : Balls V} {X : I → V} {δ : ℝ} {x y : V}

theorem step.neg (h : step C X δ x) : step C X δ (-x) := by
  apply le_trans h
  apply num_inj Prod.swap
  · intro u hu
    convert C.inv hu using 1
    simp only [Balls.diff, Prod.fst_swap, Prod.snd_swap]
    abel
  · exact fun _ _ _ _ he => Prod.swap_injective he

theorem Rich.add (hx : Rich C X δ m x) (hy : Rich C X δ n y) :
    Rich C X δ (m+n) (x+y) := by
  induction m generalizing x with
  | zero =>
    change x = 0 at hx
    rwa [zero_add,hx,zero_add]
  | succ m ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    rw [Nat.succ_add]
    exact ⟨u,v+y,hu,ih hv,add_assoc ..⟩

theorem step.pair (hx : step C X δ x) (hy : step C X δ y) : Rich C X δ 2 (x-y) :=
  ⟨x,-y,hx,⟨-y,0,hy.neg,rfl,(add_zero _).symm⟩,sub_eq_add_neg ..⟩

theorem clean [Nonempty I] (φ : I × I → J) (hp : C.precise X φ 16)
    (hc : 32 * size J * δ ≤ size I ^ 2) (hd : 0 ≤ δ) :
    ∃ S : I → Prop, size I / 2 ≤ num S ∧
      ∀ a b, S a → S b → Rich C X δ 2 (X a - X b) := by
  let bad := fun a b => ¬ step C X δ (X a-X b)
  let P := fun _ : I => True
  have ht : num P = size I := Cube.num_univ _
  have hlow : (∑ a, num (poor P bad a)) ≤ size J * δ := by
    rw [← num_pairs]
    let A := fun i : J => num (fun z : I × I => φ z = i) < δ
    have hu : num (fun z : J × I × I => A z.1 ∧ φ z.2 = z.1) ≤ size J * δ := by
      rw [num_pairs (fun i z => A i ∧ φ z = i)]
      have he : size J * δ = ∑ _ : J, δ := by simp [size]
      rw [he]
      apply sum_le_sum
      intro i _
      by_cases hi : A i
      · simpa only [hi,true_and] using (show num (fun z : I × I => φ z = i) ≤ δ from le_of_lt hi)
      · simpa [hi,num] using hd
    refine (num_inj (fun z : I × I => (φ z,z)) ?_ ?_).trans hu
    · intro z hz
      refine ⟨?_,rfl⟩
      exact lt_of_not_ge fun h => hz.2.2 (h.trans (num_mono (fun u hu => hp z u hu.symm)))
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have hh : 32 * ∑ a, num (poor P bad a) ≤ num P^2 := by
    rw [ht]
    linarith only [hlow,hc]
  have ht' : 0 < num P := ht.symm ▸ size_pos I
  refine ⟨Counting.prune P bad,by rw [← ht];exact prune_large P bad ht' hh,?_⟩
  intro a b ha hb
  obtain ⟨z,_,hu,hv⟩ := from_num ((half_pos ht').trans_le (shared_large P bad a b ha hb))
  have hu' : step C X δ (X a-X z) := not_not.mp hu
  have hv' : step C X δ (X b-X z) := not_not.mp hv
  simpa only [sub_sub_sub_cancel_right] using hu'.pair hv'

def read (v : J → V) (w : Fin n → J) := ∑ i, v (w i)

def records (C : Balls V) (v : J → V) (n : ℕ) (d : V) (w : Fin (n+1) → J) :=
  C.near (32*n+16) (d - read v w)

theorem records_count (π : V →+ H) (hp : C.reads π) (hi : Function.Injective (π ∘ X))
    (φ : I × I → J) (v : J → V) (hv : ∀ a b, C.near 16 (X a-X b-v (φ (a,b))))
    (hd : 0 ≤ δ) {d : V} (h : Rich C X δ n d) (a b : I) :
    δ ^ n ≤ num (records C v n (d + X a - X b)) := by
  induction n generalizing d a with
  | zero =>
    change d = 0 at h
    have hh : records C v 0 (d + X a - X b) (fun _ => φ (a,b)) := by
      simpa [records,read,h] using hv a b
    rw [pow_zero]
    unfold num
    exact_mod_cast card_pos.mpr (show (univ.filter (records C v 0 (d + X a - X b))).Nonempty from
      ⟨_,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  | succ n ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    let good := fun u : I × I => C.near 16 (x - Balls.diff X X u)
    let R := fun (u : I × I) w => good u ∧ records C v n (y + X u.1 - X b) w
    have hR (u) (hu : good u) : δ^n ≤ num (R u) := by
      simpa only [R,hu,true_and] using ih hy u.1
    rw [pow_succ']
    refine ((mul_le_mul_of_nonneg_right (show δ ≤ num good from hx) (pow_nonneg hd n)).trans
      (num_slice_bound R good _ hR)).trans ?_
    apply num_inj (fun z : (I × I) × (Fin (n+1) → J) => Fin.cons (φ (a,z.1.2)) z.2)
    · rintro ⟨u,w⟩ ⟨hu,hw⟩
      unfold records read at *
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      have hh := C.triangle (C.triangle hu (hv a u.2)) hw
      convert hh using 1
      · omega
      · simp only [Balls.diff]
        abel
    · rintro ⟨⟨p,q⟩,w⟩ ⟨⟨p',q'⟩,w'⟩ ⟨hu,_⟩ ⟨hu',_⟩ he
      have hφ := congrFun he 0
      have hw := funext fun i => congrFun he (Fin.succ i)
      simp only [Fin.cons_zero] at hφ
      simp only [Fin.cons_succ] at hw
      have hq := hp (hv a q)
      have hq' := hp (hv a q')
      rw [hφ] at hq
      simp only [map_sub,sub_eq_zero] at hq hq'
      have heq : q = q' := hi (sub_right_inj.mp (hq.trans hq'.symm))
      subst q'
      have hu1 := hp hu
      have hu2 := hp hu'
      simp only [Balls.diff,map_sub,sub_eq_zero] at hu1 hu2
      exact Prod.ext (Prod.ext (hi (sub_left_inj.mp (hu1.symm.trans hu2))) rfl) hw

theorem all_records (π : V →+ H) (hp : C.reads π) (hi : Function.Injective (π ∘ X))
    (φ : I × I → J) (v : J → V) (hv : ∀ a b, C.near 16 (X a-X b-v (φ (a,b))))
    (hd : 0 ≤ δ) {d : V} (h : Rich C X δ n d) (b : I) :
    size I * δ^n ≤ num (fun w => ∃ a, records C v n (d + X a - X b) w) := by
  rw [← Cube.num_univ I]
  apply (num_slice_bound (fun a => records C v n (d + X a-X b)) _ _
    (fun a _ => records_count π hp hi φ v hv hd h a b)).trans
  apply num_inj Prod.snd
  · exact fun z hz => ⟨z.1,hz⟩
  · intro u w hu hw e
    have h1 := hp hu
    have h2 := hp hw
    rw [e] at h1
    simp only [map_sub,map_add,sub_eq_zero] at h1 h2
    exact Prod.ext (hi (add_left_cancel (sub_left_inj.mp (h1.trans h2.symm)))) e

end Graph
end Cyclic.Orders.Ordered
end
