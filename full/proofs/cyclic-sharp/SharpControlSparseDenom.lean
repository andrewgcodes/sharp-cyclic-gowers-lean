import SharpControlSparseRegular

/-!
# Clearing denominators of rational passive coordinate changes

All generators and all inverse polynomials have zero constant term.
A common dilation on the inputs makes the finitely many reconstructed
coordinates integral. The dilation can be arbitrarily large.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse Finset
set_option autoImplicit false
variable {d r : ℕ} {ι κ : Type} {x : Vec d → κ → ℝ} {v : Vec d → ι → ℝ}

def Multiple (m : ℕ) (y : ℝ) := ∃ z : ℤ, y = (m:ℝ) * z

namespace Multiple
variable {m n : ℕ} {y z : ℝ}

lemma weaken (h : Multiple m y) (hd : n ∣ m) : Multiple n y := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,rfl⟩ := hd
  exact ⟨(k:ℤ)*a,by rw [ha,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc]⟩

lemma whole (h : Multiple m y) : Whole y := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨(m:ℤ)*a,by rw [Int.cast_mul,Int.cast_natCast]⟩

lemma add (h : Multiple m y) (h' : Multiple m z) : Multiple m (y+z) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := h'
  exact ⟨a+b,by rw [Int.cast_add,mul_add]⟩

lemma mul (h : Multiple m y) (h' : Multiple m z) : Multiple m (y*z) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := h'.whole
  exact ⟨a*b,by rw [Int.cast_mul,mul_assoc]⟩

lemma scale (c : ℚ) (h : Multiple (m*c.den) y) : Multiple m ((c:ℝ)*y) := by
  obtain ⟨a,rfl⟩ := h
  have hd : (c.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  refine ⟨c.num*a,?_⟩
  rw [Rat.cast_def,Nat.cast_mul,Int.cast_mul]
  field_simp

end Multiple

/-- A rational polynomial in the displayed passive coordinates, with
no constant term. Its variables need not be algebraically independent. -/
inductive Generated (x : Vec d → κ → ℝ) (v : Vec d → ι → ℝ) :
    (Vec d → ℝ) → Prop
  | zero : Generated x v (fun _ => 0)
  | horizontal (i : κ) : Generated x v (fun g => x g i)
  | central (i : ι) : Generated x v (fun g => v g i)
  | add {f h} (hf : Generated x v f) (hh : Generated x v h) :
      Generated x v (fun g => f g + h g)
  | mul {f h} (hf : Generated x v f) (hh : Generated x v h) :
      Generated x v (fun g => f g * h g)
  | scale {f} (c : ℚ) (hf : Generated x v f) : Generated x v (fun g => (c:ℝ) * f g)

namespace Generated

lemma sum {α : Type} {s : Finset α} {f : α → Vec d → ℝ}
    (hf : ∀ i ∈ s, Generated x v (f i)) :
    Generated x v (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact .zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf _ (mem_insert_self i s)).add (ih fun _ h => hf _ (mem_insert_of_mem h))

lemma clear {f : Vec d → ℝ} (hf : Generated x v f) (m : ℕ) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ ∀ g, (∀ j, Multiple q (x g j)) → (∀ i, Multiple q (v g i)) →
      Multiple m (f g) := by
  induction hf generalizing m with
  | zero => exact ⟨1,by decide,fun _ _ _ => ⟨0,by simp⟩⟩
  | horizontal i => exact ⟨m,hm,fun _ h _ => h i⟩
  | central i => exact ⟨m,hm,fun _ _ h => h i⟩
  | scale c _ ih =>
    obtain ⟨q,hq,he⟩ := ih _ (Nat.mul_pos hm c.den_pos)
    exact ⟨q,hq,fun g hx hv => Multiple.scale c (he g hx hv)⟩
  | add _ _ ih ig | mul _ _ ih ig =>
    obtain ⟨q,hq,he⟩ := ih m hm
    obtain ⟨p,hp,hh⟩ := ig m hm
    refine ⟨q*p,Nat.mul_pos hq hp,fun g hx hv => ?_⟩
    have h1 := he g (fun i => (hx i).weaken (dvd_mul_right q p))
      (fun i => (hv i).weaken (dvd_mul_right q p))
    have h2 := hh g (fun i => (hx i).weaken (dvd_mul_left p q))
      (fun i => (hv i).weaken (dvd_mul_left p q))
    first | exact h1.add h2 | exact h1.mul h2

end Generated

def Recovers (a : Vec d → Vec r) (x : Vec d → κ → ℝ) (v : Vec d → ι → ℝ) : Prop :=
  ∀ j : Fin d, ∃ f, Generated x v f ∧ ∀ g, a g = 0 → f g = g j

theorem Recovers.clear {a : Vec d → Vec r} (h : Recovers a x v) :
    ∃ q : ℕ, 0 < q ∧ ∀ g, a g = 0 → (∀ j, Multiple q (x g j)) →
      (∀ i, Multiple q (v g i)) → integral g := by
  choose f hf he using h
  choose m hm hmi using fun i => (hf i).clear 1 (by decide)
  refine ⟨∏ i, m i,prod_pos (fun i _ => hm i),fun g ha hx hv j => ?_⟩
  have hd := dvd_prod_of_mem m (mem_univ j)
  rw [← he j g ha]
  exact (hmi j g (fun i => (hx i).weaken hd) (fun i => (hv i).weaken hd)).whole

theorem section_dilation (A : Vec r →ₗ[ℝ] Vec d)
    (h : ∀ i, RatVec (A (axis i 1))) :
    ∃ q : ℕ, 0 < q ∧ ∀ u, integral u → integral (A ((q:ℝ) • u)) := by
  choose m hm hmi using fun i => (h i).clear
  let q := ∏ j, m j
  refine ⟨q,prod_pos (fun i _ => hm i),fun u hu j => ?_⟩
  rw [linear_expansion]
  apply Resolution.IsZ.sum
  intro i
  obtain ⟨k,hk⟩ := dvd_prod_of_mem m (mem_univ i)
  change q = m i * k at hk
  have hi : Resolution.IsZ (k:ℝ) := ⟨k,by simp⟩
  rw [Pi.smul_apply,smul_eq_mul,hk,Nat.cast_mul]
  convert (hmi i j).mul (hi.mul (hu i)) using 1
  ring

#print axioms Recovers.clear
#print axioms section_dilation
end Cyclic.Sharp.Transfer
