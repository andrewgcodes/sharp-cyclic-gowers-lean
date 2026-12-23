import OrdersFibreClose

/-! Convert one lifted row with a rational dilation cover into an
approximate homomorphism modulo a common integral box. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

variable {l a c s i : ℕ}

def LiftInfo (B : Balls V) (D : Finset V) (F : H → V) (d a : ℕ) [Fintype H] : Prop :=
  ∃ (W : H → V) (A : Fin d → V) (z : H → Fin d → ℚ) (T : H → V),
    (∀ x, F x = W x + read A (z x) + T x) ∧
    (∀ x y, B.near d (Cube.defect W x y)) ∧ (∀ j, Uses d D (A j)) ∧
    (∀ x, Bound (↑(2^d:ℕ)) (z x)) ∧ (∀ x y i, ∃ m : ℤ, Cube.defect z x y i = (m:ℚ)) ∧
    cnt T ≤ a ∧ ∀ x, Uses d D (T x)

lemma dil_cover (hB : Short.Lift.Stable B) (P : Fin k → V)
    (A : Fin d → V) (z : H → Q d) (W F T v : H → V)
    (hF : ∀ x, F x = W x + read A (z x) + T x)
    (hW : ∀ x y, B.near d (Cube.defect W x y))
    (hm : m < 2^i) (hv : ∀ x, Thick B t (RBox l P) (dil m F x - v x)) (x : H) :
    Thick B (t+(5*i+1)*d) (RBox l P) (read A (dil m z x) + dil m T x - v x) := by
  obtain ⟨y,hy,he⟩ := hv x
  refine ⟨y,hy,?_⟩
  have hw := B.minus he (error_dil hB W hW hm x)
  convert hw using 1
  simp only [dil,hF,smul_add,map_sub,map_nsmul]
  abel

lemma rep_close (P : Fin k → V) (β : H →+ Tor k) (F W U : H → V)
    (hW : ∀ x y, B.near d (Cube.defect W x y))
    (he : ∀ x, B.near t (F x - U x - W x - read P (rep (β x)))) (x y : H) :
    Close B P (t+t+t+d+2) (Cube.defect (F-U) x y) := by
  let v := fun x => read P (rep (β x))
  refine ⟨Cube.defect v x y,(rep_defect _ _ _ _).mono (by omega),?_⟩
  have hh := B.triangle (B.minus (B.triangle (he x) (he y)) (he (x+y))) (hW x y)
  apply B.mono (Nat.le_add_right _ 2)
  convert hh using 2
  simp only [v,Cube.defect,Pi.sub_apply]
  abel

def rowErr (d i t : ℕ) := d * ((t+(5*i+1)*d)+(t+(5*i+1)*d))
def rowBits (d k j i s t : ℕ) :=
  partBits d k (d+s) j + d + 1 + (rowErr d i t + rowErr d i t + rowErr d i t + d + 2)

variable [Fintype H]
theorem row (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0) (hB : Short.Lift.Stable B)
    (hm : 2*rowCells a c ≤ m) (hpos : 0 < rowCells a c) (hm' : m < 2^i)
    (hl : det d m (2^d) l + carry d m (2^d) l + coeff d m (2^d) l ≤ 2^j)
    (hdet : 2^j < p) (hlarge : (rowCells a c)^iterations (carry d m (2^d) l) < p)
    (F : H → V) (hf : LiftInfo B D F d a) (P : Fin k → V) (hP : ∀ i, Uses s D (P i))
    (v : H → V) (hv : cnt v ≤ c)
    (hd : ∀ x, Thick B t (RBox l P) (dil m F x - v x)) :
    ∃ U : H → V, (∀ x, Uses (rowBits d k j i s t) D (U x)) ∧
      ∀ x y, Close B P (rowBits d k j i s t) (Cube.defect (F-U) x y) := by
  obtain ⟨W,A,z,T,hF,hW,hA,hz,hr,ht,hT⟩ := hf
  let χ := Short.Lift.reduce z hr
  obtain ⟨β,U,hU,he⟩ := row_part hp hann hB hm hpos hl hdet hlarge z A χ P
    (fun i => (hA i).mono (Nat.le_add_right d s)) (fun i => (hP i).mono (Nat.le_add_left s d))
    T v hz (fun _ => rfl) ht hv (dil_cover hB P A z W F T v hF hW hm' hd)
  refine ⟨U+T,fun x => ((hU x).add (hT x)).mono (Nat.le_add_right _ _),fun x y => ?_⟩
  apply Close.mono _ (Nat.le_add_left _ _)
  apply rep_close (t := rowErr d i t) P β F W _ hW _ x y
  intro a
  rw [Pi.add_apply,hF,show W a + read A (z a) + T a - (U a + T a) - W a -
      read P (rep (β a)) = read A (z a) - (U a + read P (rep (β a))) by abel]
  exact he a

lemma row_bits_growth {d k j i s t : ℕ → ℕ} (hd : Growth d) (hk : Growth k) (hj : Growth j)
    (hi : Growth i) (hs : Growth s) (ht : Growth t) :
    Growth (fun n => rowBits (d n) (k n) (j n) (i n) (s n) (t n)) := by
  have h₁ := Growth.const 1
  have he := ht.add ((((Growth.const 5).mul hi).add h₁).mul hd)
  have hr := hd.mul (he.add he)
  have hp := ((hd.add hs).add hj).add h₁
  exact ((((((hd.mul hp).add (hk.mul hp)).add h₁).add hj).add hd).add h₁).add
    ((((hr.add hr).add hr).add hd).add (Growth.const 2))

lemma proj_growth {d m l : ℕ → ℕ} (hd : Growth d) (hm : Moderate m) (hl : Growth l) :
    Moderate (fun n => det (d n) (m n) (2^(d n)) (l n) +
      carry (d n) (m n) (2^(d n)) (l n) + coeff (d n) (m n) (2^(d n)) (l n)) := by
  have hb := Moderate.two hd
  have hh := Moderate.two ((hl.add hl).add (Growth.const 1))
  have hw := (hm.mul hb).add hb
  have hw' := hh.mul (hw.add hw)
  have hdet := Moderate.height hd hw'
  have hdim := Moderate.of_low hd
  exact (hdet.add (hdim.mul ((Moderate.bound hd hw').mul hb))).add
    (hdim.mul ((hdim.mul (hdet.mul hh)).mul hb))

#print axioms row
end Coarse
end Cyclic.Orders.Agreement
end
