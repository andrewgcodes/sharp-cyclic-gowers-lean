import U3DescentDefs
import U3CoordTest
import Mathlib.Algebra.Ring.Int.Parity

/-! Polarize a product with three one-dimensional Heisenberg factors.
For each factor the integral binomial polynomial gives an exact group
homomorphism from the real cover, sending every integer into the lattice.
Thus even on arbitrary affine lines the generator is common to all guesses. -/
noncomputable section
namespace Cyclic.U3.Guess
open Coord
set_option autoImplicit false

variable {d m : ℕ}

abbrev Slot (d : ℕ) := Option (Fin 3 × Fin d)
abbrev dim (d : ℕ) := Fintype.card (Slot d)

lemma dim_eq (d : ℕ) : dim d = 3*d+1 := by simp [dim,Slot]

def clk (d : ℕ) : Fin (dim d) := Fintype.equivFin (Slot d) none
def pos (k : Fin 3) (i : Fin d) : Fin (dim d) := Fintype.equivFin (Slot d) (some (k,i))

lemma cases_slot {P : Fin (dim d) → Prop} (hc : P (clk d))
    (hs : ∀ k i, P (pos k i)) (i : Fin (dim d)) : P i := by
  obtain ⟨a,rfl⟩ := (Fintype.equivFin (Slot d)).surjective i
  rcases a with _|⟨k,i⟩
  · exact hc
  · exact hs k i

def mix (r : Vec d) (τ : ℝ) (j : Fin (dim d)) : ℝ :=
  match (Fintype.equivFin (Slot d)).symm j with
  | none => τ
  | some (0,i) => r i + τ
  | some (1,i) => r i
  | some (_,_) => τ

def weights (C : ℝ) (α : Vec d) (j : Fin (dim d)) : ℤ :=
  Option.elim ((Fintype.equivFin (Slot d)).symm j) ⌊C⌋ (fun p => ⌊α p.2⌋)

@[simp] lemma mix_clk (r : Vec d) (τ : ℝ) : mix r τ (clk d) = τ := by
  simp [mix,clk]
@[simp] lemma mix_zero (r : Vec d) (τ : ℝ) (i : Fin d) : mix r τ (pos 0 i) = r i + τ := by
  simp [mix,pos]
@[simp] lemma mix_one (r : Vec d) (τ : ℝ) (i : Fin d) : mix r τ (pos 1 i) = r i := by
  simp [mix,pos]
@[simp] lemma mix_two (r : Vec d) (τ : ℝ) (i : Fin d) : mix r τ (pos 2 i) = τ := by
  simp [mix,pos]

@[simp] lemma weights_clk (C : ℝ) (α : Vec d) : weights C α (clk d) = ⌊C⌋ := by
  simp [weights,clk]
@[simp] lemma weights_pos (C : ℝ) (α : Vec d) (k : Fin 3) (i : Fin d) :
    weights C α (pos k i) = ⌊α i⌋ := by simp [weights,pos]

lemma mix_add (r r' : Vec d) (τ τ' : ℝ) :
    mix (r+r') (τ+τ') = mix r τ + mix r' τ' := by
  funext j
  apply cases_slot _ _ j
  · simp
  · intro k i; fin_cases k <;> simp; ring

lemma mix_integral {r : Vec d} {τ : ℝ} (hr : integral r) (ht : ∃ k : ℤ, τ = (k:ℝ)) :
    integral (mix r τ) := by
  intro j
  apply cases_slot _ _ j
  · rw [mix_clk]; exact ht
  · intro k i
    obtain ⟨a,ha⟩ := hr i
    obtain ⟨z,hz⟩ := ht
    fin_cases k
    · exact ⟨a+z,by simp [ha,hz]⟩
    · exact ⟨a,by simp [ha]⟩
    · exact ⟨z,by simp [hz]⟩

def quad (k : ℤ) (x : ℝ) := (k:ℝ) * (x * (x - 1)) / 2

lemma quad_int (k u : ℤ) : ∃ z : ℤ, quad k u = (z:ℝ) := by
  obtain ⟨a,ha⟩ := Int.even_mul_pred_self u
  have he : (u:ℝ) * (u - 1) = a + (a:ℝ) := by exact_mod_cast ha
  exact ⟨k*a,by rw [quad,he,Int.cast_mul]; ring⟩

lemma quad_mix (k : ℤ) (x y : ℝ) :
    quad k (x+y) - quad k x - quad k y = (k:ℝ) * x * y := by
  unfold quad; ring

def path (w : Fin m → ℤ) (v : Vec m) : H m :=
  ⟨v,fun i => (w i:ℝ)*v i,fun i => quad (w i) (v i)⟩

lemma path_add (w : Fin m → ℤ) (v u : Vec m) : path w (v+u) = path w v * path w u := by
  ext i <;> simp [path,quad] <;> ring

lemma path_lattice (w : Fin m → ℤ) {v : Vec m} (h : integral v) : H.Lattice (path w v) := by
  refine ⟨h,?_,?_⟩
  · intro i
    obtain ⟨z,hz⟩ := h i
    exact ⟨w i*z,by simp [path,hz]⟩
  · intro i
    obtain ⟨z,hz⟩ := h i
    simpa only [path,hz] using quad_int (w i) z

def point (C : ℝ) (α r : Vec d) (τ : ℝ) : H (dim d) :=
  path (weights C α) (mix r τ)

@[simp] lemma point_s (C : ℝ) (α r : Vec d) (τ : ℝ) : (point C α r τ).s = mix r τ := rfl
lemma point_t (C : ℝ) (α r : Vec d) (τ : ℝ) (i : Fin (dim d)) :
    (point C α r τ).t i = (weights C α i:ℝ) * mix r τ i := rfl
lemma point_z (C : ℝ) (α r : Vec d) (τ : ℝ) (i : Fin (dim d)) :
    (point C α r τ).z i = quad (weights C α i) (mix r τ i) := rfl

lemma point_add (C : ℝ) (α r r' : Vec d) (τ τ' : ℝ) :
    point C α (r+r') (τ+τ') = point C α r τ * point C α r' τ' := by
  rw [point,mix_add,path_add]; rfl

lemma point_pow (C : ℝ) (α r : Vec d) (τ : ℝ) (n : ℕ) :
    (point C α r τ)^n = point C α (fun i => n*r i) (n*τ) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    have hz : mix (fun _ : Fin d => 0) 0 = 0 := by
      funext j
      apply cases_slot _ _ j
      · simp
      · intro k i; fin_cases k <;> simp
    ext i <;> simp [point,path,hz,quad]
  | succ n ih =>
    rw [pow_succ,ih,← point_add,Nat.cast_succ,add_mul,one_mul]
    congr 1
    funext i
    simp [add_mul]

lemma point_lattice (C : ℝ) (α : Vec d) {r : Vec d} {τ : ℝ}
    (hr : integral r) (ht : ∃ k : ℤ, τ = (k:ℝ)) :
    H.Lattice (point C α r τ) := path_lattice _ (mix_integral hr ht)

lemma point_equiv (C : ℝ) (α : Vec d) {r r' : Vec d} {τ τ' : ℝ}
    (hr : integral (r'-r)) (ht : ∃ k : ℤ, τ'-τ = (k:ℝ)) :
    H.EquivMod (point C α r τ) (point C α r' τ') := by
  simpa only [← point_add,add_sub_cancel] using
    H.equiv_mul (point C α r τ) (point_lattice C α hr ht)

#print axioms path_lattice
#print axioms point_pow
#print axioms point_equiv

end Cyclic.U3.Guess
