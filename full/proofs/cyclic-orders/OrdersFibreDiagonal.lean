import OrdersFibreAllAxes
import OrdersNetworkDiagonal
import OrdersLayersRaw

/-! Integrate the diagonal term. The top difference pays only errors
in the common box. The next lower difference of the remainder pays
only sourced tags. These are separate estimates. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

open LinearLift
variable {r L : ℕ} {f : H → V}

def stepsAt (f : H → V) (c : Params r H) := alt (fun w => f (slot w c))
def diag (F : (Fin m → H) → V) (x : H) := F (fun _ => x)

def Sums (B : Balls V) (D : Finset V) (r : ℕ) (f : H → V) :=
  ∀ c : Params r H, ∃ z ∈ D, B.near 1 (stepsAt f c - z)

def output (B : Balls V) (D : Finset V) (r L : ℕ) (f : H → V) :=
  ∃ (T : H → V) (d : ℕ) (P : Fin d → V), d ≤ L ∧ (∀ i, Uses L D (P i)) ∧
    (∀ x, Uses L D (T x)) ∧ ∀ c : Params r H, Close B P L (stepsAt (f-T) c)

section
omit [Module ℚ V]
lemma steps_sub (f g : H → V) (c : Params r H) :
    stepsAt (f-g) c = stepsAt f c - stepsAt g c := by
  simp only [stepsAt,alt,Pi.sub_apply,smul_sub,sum_sub_distrib]

lemma steps_plus (f g : H → V) (c : Params r H) :
    stepsAt (f+g) c = stepsAt f c + stepsAt g c := by
  simp only [stepsAt,alt,Pi.add_apply,smul_add,sum_add_distrib]

lemma steps_int (f : H → V) (z : ℤ) (c : Params r H) :
    stepsAt (z • f) c = z • stepsAt f c := by
  simp only [stepsAt,alt,Pi.smul_apply,smul_sum,smul_comm z]

lemma steps_succ (f : H → V) (c : Params (r+1) H) :
    stepsAt f c = stepsAt f (Fin.tail c.1,c.2) - stepsAt f (Fin.tail c.1,c.2+c.1 0) :=
  (by simpa only [Fin.cons_self_tail,stepsAt] using alt_cons f (Fin.tail c.1) c.2 (c.1 0))

lemma Sums.partial {m : ℕ} (h : Sums B D (m+1) f) : Partial B D (raw (m := m) f) := by
  intro i x a b
  rw [raw_defect]
  exact h (Fin.cons a (Function.update x i b),0)

def meter (p : ℕ → V → Prop) (L : ℕ)
    (neg : ∀ {n x}, p n x → p n (-x))
    (add : ∀ {n m x y}, p n x → p m y → p (n+m+1) (x+y)) : Moments.Budget V where
  holds n x := x = 0 ∨ ∃ a : ℕ, a+1 ≤ n*(L+1) ∧ p a x
  zero := Or.inl rfl
  neg := by
    rintro _ _ (rfl|⟨a,ha,hx⟩)
    · exact Or.inl neg_zero
    · exact Or.inr ⟨a,ha,neg hx⟩
  mono := by
    rintro n m _ h (e|⟨a,ha,hx⟩)
    · exact Or.inl e
    · exact Or.inr ⟨a,ha.trans (Nat.mul_le_mul_right _ h),hx⟩
  add := by
    rintro n m x y hx hy
    rw [Nat.add_mul]
    rcases hx with rfl|⟨a,ha,hx⟩
    · rw [zero_add]
      exact hy.imp_right fun ⟨b,hb,hy⟩ => ⟨b,by omega,hy⟩
    rcases hy with rfl|⟨b,hb,hy⟩
    · exact Or.inr ⟨a,by omega,by rwa [add_zero]⟩
    exact Or.inr ⟨a+b+1,by omega,add hx hy⟩

lemma metered {p : ℕ → V → Prop} {neg add} {x : V}
    (hz : ∀ n, p n 0) (hm : ∀ {a b y}, p a y → a ≤ b → p b y)
    (h : (meter p L neg add).holds n x) : p (n*(L+1)) x := by
  rcases h with rfl|⟨a,ha,hx⟩
  · exact hz _
  · exact hm hx (by omega)

lemma high (m : ℕ) : ∃ c : ℕ, ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V]
    {B : Balls V} {L d : ℕ} {P : Fin d → V} (F : (Fin m → H) → V),
    (∀ i y a b, Close B P L (Cube.defect (line F i y) a b)) →
    ∀ u : Params (m+1) H, Close B P (c*(L+1)) (stepsAt (diag F) u) := by
  obtain ⟨c,hc⟩ := diagonal_high m
  refine ⟨c,?_⟩
  intro H V _ _ B L d P F h u
  have hh := hc (meter (Close B P) L Close.neg Close.add) F
    (fun i y a b => Or.inr ⟨L,by simp,h i y a b⟩) u
  exact metered (fun _ => Close.of_near (B.zero _)) Close.mono hh

def signFact (m : ℕ) := (m.factorial : ℤ) * (-1:ℤ)^m

def rem (m : ℕ) (f : H → V) := signFact m • f - diag (raw (m := m) f)

lemma signFact_size (m : ℕ) : (signFact m).natAbs = m.factorial := by simp [signFact,Int.natAbs_mul,Int.natAbs_pow]

lemma signFact_ne (m : ℕ) : (signFact m : ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by rw [signFact_size]; exact (Nat.factorial_pos _).ne'))

lemma near_main (m : ℕ) :
    ∃ a : ℕ, ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V] {B : Balls V}
    {D : Finset V} {f : H → V}, Sums B D (m+1) f →
    ∀ u : Params m H, Near B D a (stepsAt (diag (raw (m:=m) f)) u - signFact m • raw f u.1) := by
  obtain ⟨c,hc⟩ := diagonal_main m
  refine ⟨c*(1+1),?_⟩
  intro H V _ _ B D f h u
  have hh := hc (meter (Near B D) 1 Near.neg Near.add) (raw f)
    (fun i x a b => Or.inr ⟨1,by simp,(show Defects B D (line (raw f) i x)
       from h.partial i x).one a b⟩) (raw_vanish _) (raw_symm _) u
  rw [signFact,mul_smul,natCast_zsmul]
  exact metered (fun j => ⟨0,Uses.zero _ _,by rw [sub_zero]; exact B.zero _⟩) Near.mono hh
end

lemma near_rem (m : ℕ) :
    ∃ a : ℕ, ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
    {B : Balls V} {D : Finset V} {f : H → V}, Short.Lift.Stable B → Sums B D (m+1) f →
    ∀ u : Params m H, Near B D a (stepsAt (rem m f) u) := by
  obtain ⟨a,h⟩ := near_main m
  refine ⟨1+m.factorial+a+1,?_⟩
  intro H V _ _ _ B D f hB hf u
  obtain ⟨v,hv,he⟩ := hf (Fin.cons u.2 u.1,0)
  change B.near 1 (alt (fun w => f (slot w (Fin.cons u.2 u.1,(0:H)))) - v) at he
  rw [alt_cons,zero_add] at he
  have h₀ : Near B D (1+m.factorial) (signFact m • (raw f u.1 - stepsAt f u)) := by
    have hs : (signFact m).natAbs ≤ 2^m.factorial := by rw [signFact_size]; exact Nat.lt_two_pow_self.le
    refine ⟨_,(Uses.mem hv).zsmul hs,?_⟩
    rw [← smul_sub,← Int.cast_smul_eq_zsmul ℚ]
    exact B.mono (Nat.le_add_right _ _) (hB _ he)
  rw [rem,steps_sub,steps_int]
  have ht := h₀.neg.sub (h hf u)
  rw [smul_sub] at ht
  convert ht using 1
  abel

#print axioms high
#print axioms near_rem
end Coarse
end Cyclic.Orders.Agreement
end
