import SharpDescentArc
import GowersGrid

/-! Each clock interval has a digit word. The separation between
intervals ensures that all internal square relations hold digitwise. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open Counting MeasureTheory Finset
open scoped Classical
open Cyclic.DescentSharp (Index write write_lt write_inj write_add digits digits_lt limit)
set_option autoImplicit false

variable {r b M : ℕ} {c : ℝ}

def arc (b : ℕ) (c : ℝ) (t : Pair r M) :=
  cell r (limit r b) (write (2*b) (digits t)) c

def tile (t : Pair r b) := arc b (1/8) t

lemma arc_meas (b : ℕ) (c : ℝ) (t : Pair r M) : MeasurableSet (arc b c t) :=
  cell_meas _ _ _ _

lemma arc_code (hb : 0 < b) (hm : M ≤ b) (t : Pair r M) :
    write (2*b) (digits t) < limit r b := by
  apply write_lt (by omega)
  intro i
  have hi : digits t i < M := Fin.isLt _
  omega

lemma arc_volume (hb : 0 < b) (hm : M ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : Pair r M) :
    (haar (dim r)).real (arc b c t) = c / (limit r b:ℝ) :=
  cell_volume _ (arc_code hb hm t) hc hc'

lemma digits_inj {u v : Pair r M} (h : digits u = digits v) : u = v := by
  apply Prod.ext
  · funext i
    exact Fin.ext (by simpa only [digits,Fin.append_left] using congrFun h (Fin.castAdd r i))
  · funext i
    exact Fin.ext (by simpa only [digits,Fin.append_right] using congrFun h (Fin.natAdd r i))

lemma arc_unique (hb : 0 < b) (hm : M ≤ b) (hc : c ≤ 1)
    {u v : Pair r M} {x : Torus (dim r)} (hu : x ∈ arc b c u) (hv : x ∈ arc b c v) : u = v := by
  have hd (t : Pair r M) (i : Fin (r+r)) : digits t i < 2*b := by
    have hi : digits t i < M := Fin.isLt _
    omega
  exact digits_inj (write_inj (by omega) (hd _) (hd _) (cell_unique hu hv hc))

lemma tile_unique (hb : 0 < b) {u v : Pair r b} {x : Torus (dim r)}
    (hu : x ∈ tile u) (hv : x ∈ tile v) : u = v :=
  arc_unique hb le_rfl (by norm_num : (1:ℝ)/8 ≤ 1) hu hv

lemma tile_sum (hb : 0 < b) {u v : Pair r b} {x y : Torus (dim r)}
    (hx : x ∈ tile u) (hy : y ∈ tile v) :
    x+y ∈ cell r (limit r b) (write (2*b) (fun i => digits u i + digits v i)) (1/8+1/8) := by
  rw [← write_add]
  exact cell_add hx hy (by rw [write_add]; exact write_lt (by omega) (digits_lt u v)) (by norm_num)

theorem tile_square (hb : 0 < b) {u v t w : Pair r b} {x y z a : Torus (dim r)}
    (hx : x ∈ tile u) (hy : y ∈ tile v) (hz : z ∈ tile t) (ha : a ∈ tile w)
    (he : x+y=z+a) (i : Fin (r+r)) :
    digits u i + digits v i = digits t i + digits w i := by
  have h := tile_sum hb hx hy
  rw [he] at h
  have h' := cell_unique h (tile_sum hb hz ha) (by norm_num)
  exact congrFun (write_inj (by omega) (digits_lt u v) (digits_lt t w) h') i

lemma realize_digits (f : Fin (r+r) → ℕ) (hf : ∀ i, f i < b) :
    ∃ t : Pair r b, digits t = f := by
  refine ⟨(fun i => ⟨f (Fin.castAdd r i),hf _⟩,fun i => ⟨f (Fin.natAdd r i),hf _⟩),?_⟩
  funext i
  induction i using Fin.addCases with
  | left i => simp [digits]
  | right i => simp only [digits,Fin.append_right]

#print axioms tile_square

end Cyclic.Sharp.Lower
