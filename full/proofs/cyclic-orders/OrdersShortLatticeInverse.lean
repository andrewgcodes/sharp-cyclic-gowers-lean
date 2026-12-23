import OrdersShortLatticeChart

/-! Successive coordinate correction gives the inverse map. The
strict triangular dependence and monotone weights ensure that each
filtration level is both preserved and detected. -/
noncomputable section
namespace Cyclic.Orders.Nil.LatticeChart.Frame
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d n : ℕ} {G : LogGroup d} {L : Set (Vec d)}
variable (F : Frame G L) {x y : Vec d} {i : Fin d}

def update (z x : Vec d) (i : Fin d) :=
  x + axis i ((F.col i i)⁻¹ * (z i - F.encode x i))

def iterate (z : Vec d) : ℕ → Vec d
  | 0 => 0
  | n+1 => if h : n < d then F.update z (iterate z n) ⟨n,h⟩ else iterate z n

def decode (z : Vec d) := F.iterate z d

lemma update_before (z x : Vec d) (i : Fin d) : Before i (F.update z x i) x := by
  intro j hj
  simp only [update,Pi.add_apply,axis,if_neg hj.ne,add_zero]

lemma update_eq (z x : Vec d) (i : Fin d) : F.encode (F.update z x i) i = z i := by
  have he := F.encode_diff (F.update_before z x i)
  have hh : F.update z x i i - x i = (F.col i i)⁻¹ * (z i - F.encode x i) := by
    rw [update,Pi.add_apply,axis_self,add_sub_cancel_left]
  rw [hh,mul_comm _ (F.col i i),mul_inv_cancel_left₀ (F.positive i).ne'] at he
  exact sub_left_inj.mp he

lemma iterate_eq (z : Vec d) (n : ℕ) (hn : n ≤ d) :
    ∀ i : Fin d, i.val < n → F.encode (F.iterate z n) i = z i := by
  induction n with
  | zero => exact fun _ h => by omega
  | succ n ih =>
    intro i hi
    rw [iterate,dif_pos (show n < d from hn)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact (F.encode_before (F.update_before z (F.iterate z n) ⟨n,hn⟩) i h).trans
        (ih (by omega) i h)
    · have he : i = ⟨n,hn⟩ := Fin.ext h
      subst i
      exact F.update_eq _ _ _

@[simp] lemma encode_decode (z : Vec d) : F.encode (F.decode z) = z :=
  funext fun i => F.iterate_eq z d le_rfl i i.isLt

@[simp] lemma decode_encode (x : Vec d) : F.decode (F.encode x) = x :=
  F.reflect_eq (F.encode_decode _)

@[simp] lemma decode_zero : F.decode 0 = 0 := F.reflect_eq (by simp)

lemma encode_integral (x : Vec d) : F.encode x ∈ L ↔ integral x := ⟨F.detect_mem,F.encode_mem⟩

lemma decode_integral (x : Vec d) : integral (F.decode x) ↔ x ∈ L := by
  rw [← F.encode_integral,F.encode_decode]

theorem encode_level (n : ℕ) (x : Vec d) : G.level n (F.encode x) ↔ G.level n x := by
  constructor
  · intro h i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      have hp : Before i x 0 := fun j hj => ih j hj ((G.sorted hj.le).trans_lt hi)
      have he := F.encode_diff hp
      rw [F.encode_zero,Pi.zero_apply,h i hi,sub_self,sub_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_right (F.positive i).ne'
  · intro h i hi
    have hp : Before i x 0 := fun j hj => h j ((G.sorted hj.le).trans_lt hi)
    have he := F.encode_diff hp
    rw [F.encode_zero,Pi.zero_apply,h i hi,sub_self,zero_mul,sub_zero] at he
    exact he

lemma decode_level (n : ℕ) (x : Vec d) : G.level n (F.decode x) ↔ G.level n x := by
  rw [← F.encode_level n (F.decode x),F.encode_decode]

lemma triangular (i : Fin d) : ∃ a : ℚ, 0 < a ∧ ∀ x y : Vec d,
    (∀ j, j < i → x j = y j) → F.encode x i - F.encode y i = (x i - y i)*a := by
  obtain ⟨a,ha⟩ := F.col_rat i i
  have hp := F.positive i
  rw [ha] at hp
  exact ⟨a,by exact_mod_cast hp,fun _ _ hx => by rw [F.encode_diff hx,ha]⟩

#print axioms encode_decode
#print axioms encode_level
#print axioms decode_integral
end Cyclic.Orders.Nil.LatticeChart.Frame
end
