import OrdersCornerWordResidual

/-! On the real subgroup the connected relation becomes
a literal integer combination by the covering property of the
same period space. The first block of coefficients is unchanged. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



open NearFour (Vec)
open NearFour.Slope (read Gap)
open Joint.Drift (step real Space project)
variable {r a b L : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}

def digits (s a b L n m : ℕ) := max (max s (a+n)) (max m (b+L)) + 2

lemma budget (s a b L n m r : ℕ) (hr : r ≤ 2^b) :
    ((2:ℝ)^s+2^m+2^(a+n)) + (r:ℝ)*2^L ≤ 2^digits s a b L n m := by
  let c := max (max s (a+n)) (max m (b+L))
  have grow (j : ℕ) (hj : j ≤ c) : (2:ℝ)^j ≤ 2^c :=
    pow_le_pow_right₀ (by norm_num) hj
  have hr' : (r:ℝ)*2^L ≤ 2^c := by
    apply le_trans _ (grow (b+L) (by dsimp [c];omega))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  change _ ≤ (2:ℝ)^(c+2)
  rw [pow_add (2:ℝ) c 2]
  linarith only [hr',grow s (by dsimp [c];omega),grow m (by dsimp [c];omega),
    grow (a+n) (by dsimp [c];omega)]

theorem decode (hg : Gap U W (2^L)) (hr : r ≤ 2^b) (hd : d ≤ 2^a)
    {P : Fin d → Space U W} {x : Space U W} {y : ℝ}
    (hc : Close (step U W) (2^s) (x - real U W y))
    (h : Near (step U W) P n m x) :
    IBox (digits s a b L n m) (Fin.append (scalar ∘ P) U) y := by
  obtain ⟨v,⟨z,hz,rfl⟩,he⟩ := h
  have H := (hc.neg.add he).add (generators P hd hz)
  have h' : Close (step U W) (2^s+2^m+2^(a+n))
      (real U W (y - ev (scalar ∘ P) z)) := by
    convert H using 1
    rw [map_sub]
    abel
  have hh := Drift.restore hg h' (budget s a b L n m r hr)
  have hv : IBox n (scalar ∘ P) (ev (scalar ∘ P) z) := ⟨z,hz,rfl⟩
  have hy := (hv.mono (show n ≤ digits s a b L n m by unfold digits;omega)).append hh
  rwa [show ev (scalar ∘ P) z + (y - ev (scalar ∘ P) z) = y by abel] at hy

theorem read_alt (hg : Gap U W (2^L)) (hr : r ≤ 2^b) (hd : d ≤ 2^a)
    {P : Fin d → Space U W} (f : Word s → Space U W)
    (h : Near (step U W) P n m (alt f)) :
    IBox (digits s a b L n m) (Fin.append (scalar ∘ P) U) (alt (scalar ∘ f)) := by
  exact decode hg hr hd (alternating f) h

open NearFour.Slope (alt4)
theorem read_line (hg : Gap U W (2^L)) (hr : r ≤ 2^b) (hd : d ≤ 2^a)
    {P : Fin d → Space U W} (f : H → Space U W) (q : H × H × H)
    (h : Near (step U W) P n m (alt4 f q)) :
    IBox (digits 2 a b L n m) (Fin.append (scalar ∘ P) U) (alt4 (scalar ∘ f) q) := by
  apply decode hg hr hd _ h
  have he := ((residual (f q.1)).add (residual (f q.2.1))).add
    ((residual (f q.2.2)).add (residual (f (q.1+q.2.1-q.2.2)))).neg
  rw [show (2:ℝ)^2=1+1+(1+1) by norm_num]
  convert he using 1
  simp only [alt4,Function.comp_apply,map_add,map_sub]
  abel

#print axioms decode
#print axioms read_alt
#print axioms read_line
end Cyclic.Orders.Joint.Corners
end
