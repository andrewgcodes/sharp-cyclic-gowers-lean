import DenomReturnActive

/-! Variable integer words whose letters are scaled lifts. The ambient
group G may itself be a product of four independent cube arguments. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G : Type} [AddCommGroup G]
variable {f g : G → ℝ}

def Lift (m : ℕ) (Y : G → ℚ) :=
  (∀ x, |Y x| ≤ (2:ℚ)^m) ∧ (∀ x y, ∃ z : ℤ, defect Y x y = (z:ℚ))

def Vary (m : ℕ) (f : G → ℝ) :=
  ∃ d ≤ m, ∃ (Y : Fin d → G → ℚ) (α : Fin d → ℝ),
    (∀ i, Lift m (Y i)) ∧ ∀ x, IBox m (fun i => Y i x • α i) (f x)

theorem Lift.mono {Y : G → ℚ} (h : Lift m Y) (hm : m ≤ n) : Lift n Y :=
  ⟨fun x => (h.1 _).trans (pow_le_pow_right₀ (by norm_num) hm), h.2⟩

theorem Lift.one (m : ℕ) : Lift m (fun _ : G => 1) :=
  ⟨fun _ => by rw [abs_one]; exact one_le_pow₀ (by norm_num),
    fun _ _ => ⟨1,by simp [defect]⟩⟩

theorem Vary.mono (h : Vary m f) (hm : m ≤ n) : Vary n f := by
  obtain ⟨d,hd,Y,α,hY,hf⟩ := h
  exact ⟨d,hd.trans hm,Y,α,fun i => (hY i).mono hm,fun x => (hf x).mono hm⟩

theorem Vary.zero (m : ℕ) : Vary m (fun _ : G => 0) :=
  ⟨0,Nat.zero_le _,fun _ _ => 1,0,fun _ => Lift.one m,fun _ => IBox.zero _ _⟩

theorem Vary.const (v : ℝ) : Vary 1 (fun _ : G => v) := by
  refine ⟨1,le_rfl,fun _ _ => 1,fun _ => v,fun _ => Lift.one 1,?_⟩
  intro x
  simpa only [one_smul] using IBox.one v 1

theorem Vary.neg (h : Vary m f) : Vary m (fun x => -f x) := by
  obtain ⟨d,hd,Y,α,hY,hf⟩ := h
  refine ⟨d,hd,Y,α,hY,fun x => ?_⟩
  exact Network.Word.neg (P := fun i => Y i x • α i) (M := 2^m) (hf x)

theorem Vary.add (h : Vary m f) (h' : Vary n g) : Vary (m+n) (fun x => f x + g x) := by
  obtain ⟨d,hd,Y,α,hY,hf⟩ := h
  obtain ⟨e,he,Z,β,hZ,hg⟩ := h'
  refine ⟨d+e,Nat.add_le_add hd he,Fin.append Y Z,Fin.append α β,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (hY i).mono (Nat.le_add_right _ _)
    | right i => rw [Fin.append_right]; exact (hZ i).mono (Nat.le_add_left _ _)
  · intro x
    have h₁ := (hf x).mono (Nat.le_add_right m n)
    have h₂ := (hg x).mono (Nat.le_add_left n m)
    have h₃ := h₁.append h₂
    convert h₃ using 1
    funext i
    induction i using Fin.addCases <;> simp

theorem Vary.sub (h : Vary m f) (h' : Vary n g) : Vary (m+n) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Vary.sum (F : Fin d → G → ℝ) (h : ∀ i, Vary m (F i)) :
    Vary (d*m) (fun x => ∑ i, F i x) := by
  induction d with
  | zero => simpa using (Vary.zero (G := G) 0)
  | succ d ih =>
    have hh := (h 0).add (ih (fun i => F i.succ) (fun i => h _))
    simpa only [Fin.sum_univ_succ,Nat.succ_mul,Nat.add_comm (d*m) m] using hh

theorem Vary.linear {z : G → Fin d → ℚ} (L : (Fin d → ℚ) →ₗ[ℚ] ℝ)
    (hz : ∀ i, Lift m (fun x => z x i)) :
    Vary (d+m) (fun x => L (z x)) := by
  refine ⟨d,Nat.le_add_right _ _,fun i x => z x i,fun i => L (Pi.single i 1),
    fun i => (hz i).mono (Nat.le_add_left _ _),?_⟩
  intro x
  refine ⟨fun _ => 1,fun _ => Nat.one_le_two_pow,?_⟩
  have he : z x = ∑ i, z x i • (Pi.single i 1 : Fin d → ℚ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    L (z x) = L (∑ i, z x i • (Pi.single i 1 : Fin d → ℚ)) := congrArg L he
    _ = _ := by simp only [map_sum,map_smul,ev,one_smul]

theorem Vary.fixed {P : Fin d → ℝ} (hf : ∀ u, IBox m P (f u)) : Vary (d+m) f := by
  refine ⟨d,Nat.le_add_right _ _,fun _ _ => 1,P,fun _ => Lift.one _,?_⟩
  intro x
  simpa only [one_smul] using (hf x).mono (Nat.le_add_left m d)

#print axioms Vary.linear
#print axioms Vary.sum
end Cyclic.Denom.Return
end
