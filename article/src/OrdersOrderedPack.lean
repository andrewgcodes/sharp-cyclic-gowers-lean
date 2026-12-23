import OrdersOrderedRecords
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Counting Cube
namespace Graph
variable {I J Z L : Type} [Fintype I] [Fintype J] [Fintype Z] [Fintype L]
  [Nonempty I] [Nonempty Z] [AddCommGroup H] [AddCommGroup V]

def density (I : Type) [Fintype I] (l : ℕ) : ℝ := size I / 2^(l+5)

theorem density_pos (I : Type) [Fintype I] [Nonempty I] (l : ℕ) :
    0 < density I l := div_pos (size_pos _) (by positivity)

theorem density_bound (hc : size J ≤ 2^l * size I) :
    32 * size J * density I l ≤ size I ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right hc (density_pos I l).le
  unfold density at *
  rw [show 2^(l+5) = (2:ℝ)^l*32 by rw [pow_add];norm_num] at hh ⊢
  have he : 32 * (2:ℝ)^l * size I * (size I / (2^l*32)) = size I ^ 2 := by
    field_simp
  linarith only [hh,he]

omit [Nonempty I] in
theorem record_size (hc : size J ≤ 2^l * size I) (hc' : size L ≤ 2^j) :
    size (L × (Fin (n+1) → J)) ≤ 2^(j + l*(n+1) + (l+5)*n) * (size I * density I l^n) := by
  rw [size_prod,show size (Fin (n+1) → J) = size J ^ (n+1) by simp [size]]
  refine (mul_le_mul hc' (pow_le_pow_left₀ (size_nonneg _) hc _) (by
    exact pow_nonneg (size_nonneg _) _) (by positivity)).trans ?_
  unfold density
  rw [pow_add (2:ℝ) (j + l*(n+1)),pow_add (2:ℝ) j,pow_mul (2:ℝ) l,pow_mul (2:ℝ) (l+5),div_pow,mul_pow,pow_succ (size I) n]
  exact le_of_eq (by field_simp)

theorem pack {C : Balls V} {X : I → V}
    (π : V →+ H) (hp : C.reads π) (hi : Function.Injective (π ∘ X))
    (φ : I × I → J) (hφ : C.precise X φ 16) (hc : size J ≤ 2^l * size I)
    (D : Z → V) (hD : ∀ z, Rich C X (density I l) n (D z))
    (k : Z → L) (hs : size L ≤ 2^j) (hk : ∀ z w, k z = k w → π (D z) = π (D w)) :
    ∃ f : Ordered.Idx (j + l*(n+1) + (l+5)*n) → Z,
      ∀ z, ∃ i, C.near ((32*n+16)+(32*n+16)) (D z - D (f i)) := by
  let v := fun i => Balls.diff X X (Function.invFun φ i)
  have hv (a b) : C.near 16 (X a - X b - v (φ (a,b))) :=
    hφ _ _ (Function.invFun_eq ⟨(a,b),rfl⟩).symm
  let b := Classical.arbitrary I
  let R := fun (z : Z) (w : L × (Fin (n+1) → J)) => k z = w.1 ∧
    ∃ a, records C v n (D z + X a - X b) w.2
  have hc' : 0 < size I * (density I l)^n := mul_pos (size_pos _) (pow_pos (density_pos _ _) _)
  have hr (z) : size I * (density I l)^n ≤ num (R z) := by
    refine (all_records π hp hi φ v hv (density_pos I l).le (hD z) b).trans ?_
    exact num_inj (fun w => (k z,w)) (fun _ hw => ⟨rfl,hw⟩)
      (fun _ _ _ _ he => congrArg Prod.snd he)
  obtain ⟨T,hT,ht⟩ := disjoint_selection R _ hc' hr
  have hn : Nonempty ↥T := by
    obtain ⟨a,_⟩ := ht (Classical.arbitrary Z)
    exact ⟨a⟩
  have hcT : size ↥T ≤ 2^(j + l*(n+1) + (l+5)*n) := by
    rw [size,Fintype.card_coe]
    exact le_of_mul_le_mul_right (hT.trans (record_size hc hs)) hc'
  obtain ⟨f,hf⟩ := decode hcT
  refine ⟨fun i => (f i).val,fun z => ?_⟩
  obtain ⟨a,w,⟨h1,x,hx⟩,⟨h2,y,hy⟩⟩ := ht z
  obtain ⟨i,hi'⟩ := hf a
  have hd := hk z a (h1.trans h2.symm)
  have h := C.join hx (C.symm hy)
  have he := hp h
  simp only [map_sub,map_add,hd,sub_eq_zero] at he
  have hxy : x = y := hi (add_left_cancel (sub_left_inj.mp he))
  refine ⟨i,?_⟩
  simpa only [hi',hxy,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using h

end Graph
end Cyclic.Orders.Ordered
end
