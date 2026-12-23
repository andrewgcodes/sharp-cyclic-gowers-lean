import DenomReturnExpansion

/-! On the auxiliary group, the third differences of translated Z terms
are bounded integer words in scaled lifts on the whole cube group. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G U : Type} [AddCommGroup G] [AddCommGroup U]

theorem Lift.translate {Y : U → ℚ} (h : Lift m Y) (A : G → U)
    (ha : ∀ x y, A (x+y) = A x + A y) (s : U) :
    Lift (m+1) (fun x => Y (A x+s)-Y s) := by
  constructor
  · intro x
    apply (abs_sub _ _).trans
    rw [pow_succ,mul_two]
    exact add_le_add (h.1 _) (h.1 _)
  · intro x y
    have h₁ : Strip.Whole (defect Y (A x) (A y+s)) := h.2 _ _
    have h₂ : Strip.Whole (defect Y (A x) s) := h.2 _ _
    change Strip.Whole _
    convert h₁.sub h₂ using 1
    simp only [defect,ha,add_assoc]
    abel

theorem Vary.single {Y : G → ℚ} (hy : Lift m Y) (hm : 1 ≤ m)
    (α : ℝ) (c : G → ℚ) (hc : ∀ u, ∃ i : ℤ, i.natAbs ≤ 2^m ∧ c u = (i:ℚ)) :
    Vary m (fun u => (c u * Y u) • α) := by
  refine ⟨1,hm,fun _ => Y,fun _ => α,fun _ => hy,?_⟩
  intro u
  obtain ⟨i,hi,he⟩ := hc u
  exact ⟨fun _ => i,fun _ => hi,by simp [he,ev,mul_smul,Int.cast_smul_eq_zsmul]⟩

theorem Vary.shifted {Y : U → ℚ} (hy : Lift m Y)
    (A : G → U) (ha : ∀ x y, A (x+y) = A x + A y) (s : U)
    (α : ℝ) (c : G → ℚ) (hc : ∀ u, ∃ i : ℤ, i.natAbs ≤ 2^b ∧ c u = (i:ℚ))
    (hb : m+1 ≤ b) :
    Vary (b+b) (fun u => (c u * Y (A u+s)) • α) := by
  have h₁ := Vary.single ((hy.translate A ha s).mono hb) (by omega) α c hc
  have h₂ := Vary.single (Lift.one b) (by omega) (Y s • α) c hc
  convert h₁.add h₂ using 1
  funext u
  simp only [mul_one,← mul_smul,← add_smul,← mul_add,sub_add_cancel]

def term (X Y : H p j → ℚ) (s : J p j) (α : ℝ) (A : Box (J p j) → J p j)
    (u : Box (J p j)) : ℝ :=
  (-defect X (ρ p j (A u+s)) (ρ p j u.2.1) * Y (ρ p j (A u+s))) • α

def carryBits (m : ℕ) := m+m+6

theorem vary_term {X Y : H p j → ℚ} (hx : Strip.Char m X) (hy : Strip.Char m Y)
    (s : J p j) (α : ℝ) (A : Box (J p j) → J p j)
    (ha : ∀ x y, A (x+y) = A x+A y) :
    Vary (carryBits m+carryBits m) (term X Y s α A) := by
  have h : Lift m (fun x => Y (ρ p j x)) := (hy.pull (ρ p j)).2
  let c := fun u : Box (J p j) => -defect X (ρ p j (A u+s)) (ρ p j u.2.1)
  apply Vary.shifted h A ha s α c _ (by unfold carryBits; omega)
  intro u
  have h₁ (x a) : Strip.Whole (-defect X x a) :=
    Strip.Whole.neg (hx.2.2 x a)
  have h₂ (x a) : |-defect X x a| ≤ (2:ℚ)^(carryBits m) := by
    rw [abs_neg,defect]
    apply (abs_sub _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add (hx.2.1 _) (hx.2.1 _)))
      (hx.2.1 _)).trans
    have h₃ : m+2 ≤ carryBits m := by unfold carryBits; omega
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h₃)
    rw [pow_add]
    linarith only [show (0:ℚ) ≤ 2^m by positivity]
  exact Strip.bounded_integer (h₁ _ _) (h₂ _ _)

def zBits (m : ℕ) := 10*carryBits m

theorem vary_Z [NeZero p] {X Y : H p j → ℚ} (hx : Strip.Char m X) (hy : Strip.Char m Y)
    (s : J p j) (α : ℝ) :
    Vary (zBits m) (delta (fun z => Z X Y (z+s) • α)) := by
  let A := fun u : Box (J p j) => u.1
  let B := fun u : Box (J p j) => u.1+u.2.2.1
  let C := fun u : Box (J p j) => u.1+u.2.2.2
  let D := fun u : Box (J p j) => u.1+u.2.2.1+u.2.2.2
  have h₁ := vary_term hx hy s α A (fun _ _ => rfl)
  have h₂ := vary_term hx hy s α B (by intro x y; simp only [B,Prod.fst_add,Prod.snd_add]; abel)
  have h₃ := vary_term hx hy s α C (by intro x y; simp only [C,Prod.fst_add,Prod.snd_add]; abel)
  have h₄ := vary_term hx hy s α D (by intro x y; simp only [D,Prod.fst_add,Prod.snd_add]; abel)
  have hplane := ((h₁.sub h₂).sub (h₃.sub h₄)).neg
  choose r t hr ht he using fun u : Box (J p j) =>
    Strip.carry hx hy (u.1+s) u.2.1 u.2.2.1 u.2.2.2
  have hb : 1 ≤ carryBits m := by unfold carryBits; omega
  have hr' := Vary.single (G := Box (J p j)) (Lift.one _) hb α (fun u => (r u:ℚ))
    (fun u => ⟨_,hr u,rfl⟩)
  let Y' := fun u : Box (J p j) => Y (ρ p j u.2.1)
  have hy' : Lift m Y' := by
    refine ⟨fun _ => hy.2.1 _,?_⟩
    intro u v
    simp only [Y',defect,Prod.fst_add,Prod.snd_add,map_add]
    exact hy.2.2 _ _
  have ht' := Vary.single (hy'.mono (by unfold carryBits; omega : m ≤ carryBits m)) hb α
    (fun u => (t u:ℚ)) (fun u => ⟨_,ht u,rfl⟩)
  have hfinal := ((hplane.add hr').add ht').mono (n := zBits m) (by unfold zBits; omega)
  convert hfinal using 1
  funext u
  have hd : delta (fun z => Z X Y (z+s) • α) u = delta (Z X Y) (u.1+s,u.2) • α := by
    rw [← delta_shift]
    simp only [delta,alt,sub_smul]
  rw [hd,he u]
  simp only [term,A,B,C,D,Y',plane,mul_one,neg_smul,add_smul,sub_smul,
    show u.1+s+u.2.2.1 = u.1+u.2.2.1+s by abel,
    show u.1+s+u.2.2.2 = u.1+u.2.2.2+s by abel,
    show u.1+u.2.2.1+s+u.2.2.2 = u.1+u.2.2.1+u.2.2.2+s by abel]

#print axioms vary_Z
end Cyclic.Denom.Return
end
