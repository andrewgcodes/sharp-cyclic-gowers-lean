import OrdersUnitsProduct
import OrdersDenomMatrixMetric

/-! Split a suspension into block suspensions, keeping the clock.
Newton interpolation realizes both the restriction and its smooth
left inverse on the entire coordinate space. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units.Clock
open Period
open Interleaved (model read)
open scoped ContDiff
set_option autoImplicit false
variable {a b : ℕ}

def make (G : Model a) (s : ℝ) (p : ℝ → Vec a) : Jet G :=
  (raw G).decode (pack G s p)

lemma tick_make (G : Model a) (s : ℝ) (p : ℝ → Vec a) :
    tick G (make G s p) = s := by rw [tick,make,Raw.encode_decode,clock_pack]

lemma time_make (G : Model a) (s : ℝ) {p : ℝ → Vec a} (hp : Lower G p) (t : ℝ) :
    atTime G (make G s p) t = p t := by
  rw [atTime,make,Raw.encode_decode,value_pack G hp]

lemma integral_make (G : Model a) {s : ℝ} {p : ℝ → Vec a} (hs : ∃ z : ℤ, s = z)
    (hp : ∀ n : ℤ, integral (p n)) : integral (make G s p) :=
  (raw G).decode_integral (integral_pack G hs (fun n => by rw [← Int.cast_natCast];exact hp n))

lemma smooth_coeff {p : Vec b → ℝ → ℝ} (hp : ∀ t, ContDiff ℝ ∞ (fun x => p x t)) (j : ℕ) :
    ContDiff ℝ ∞ (fun x => coeff (p x) j) := by
  induction j generalizing p with
  | zero => exact hp 0
  | succ j ih => exact ih (p := fun x => delta (p x)) (fun t => (hp (t+1)).sub (hp t))

lemma smooth_make (G : Model a) {s : Vec b → ℝ} {p : Vec b → ℝ → Vec a}
    (hs : ContDiff ℝ ∞ s) (hp : ∀ t, ContDiff ℝ ∞ (fun x => p x t)) :
    ContDiff ℝ ∞ (fun x => make G (s x) (p x)) := by
  refine (raw G).decode_smooth.comp (f := fun x => pack G (s x) (p x)) ?_
  apply contDiff_pi.mpr
  refine keys G ?_ ?_
  · change ContDiff ℝ ∞ (fun x => clock G (pack G (s x) (p x)))
    simp only [clock_pack]
    exact hs
  intro i j
  change ContDiff ℝ ∞ (fun x => terms G (pack G (s x) (p x)) i j)
  simp only [terms_pack]
  exact smooth_coeff (p := fun x t => p x t i) (fun t => contDiff_pi.mp (hp t) i) _

lemma smooth_at (G : Model a) (t : ℝ) : ContDiff ℝ ∞ (fun x => atTime G x t) :=
  (smooth_time G).comp (contDiff_id.prodMk contDiff_const)

variable {ι : Type} [Fintype ι] {d : ι → ℕ} (J : ∀ i, Model (d i))

abbrev parts (i : ι) := H (J i)
abbrev joint := model (parts J)

def split (i : ι) (x : Jet (model J)) : Jet (J i) :=
  make (J i) (tick (model J) x) (fun t => read J (atTime (model J) x t) i)

lemma split_tick (i : ι) (x : Jet (model J)) :
    tick (J i) (split J i x) = tick (model J) x := tick_make _ _ _

lemma split_time (i : ι) (x : Jet (model J)) (t : ℝ) :
    atTime (J i) (split J i x) t = read J (atTime (model J) x t) i := by
  apply time_make
  intro j
  have h := value_lower (model J) ((raw (model J)).encode x) (Interleaved.key J i j)
  rw [show (model J).w (Interleaved.key J i j) = _ from Interleaved.weight_key J i j] at h
  exact h

lemma split_mul (i : ι) (x y : Jet (model J)) :
    split J i ((H (model J)).mul x y) = (H (J i)).mul (split J i x) (split J i y) := by
  refine ext_ordered (J i) ?_ (fun t => ?_)
  · rw [split_tick,tick_mul,tick_mul,split_tick,split_tick]
  rw [split_time,atTime_mul,Interleaved.read_mul,atTime_mul,split_time,split_time,split_tick]

lemma split_lattice (i : ι) {x : Jet (model J)} (hx : integral x) :
    integral (split J i x) :=
  integral_make _ (tick_int _ hx) (fun n =>
    (Interleaved.integral_iff J _).mp (atTime_int _ hx n) i)

lemma split_smooth (i : ι) : ContDiff ℝ ∞ (split J i) :=
  smooth_make (J i) (p := fun x t => read J (atTime (model J) x t) i)
    (smooth_tick _) (fun t => contDiff_pi.mpr fun j =>
      contDiff_pi.mp (smooth_at (model J) t) (Interleaved.key J i j))

lemma split_level (i : ι) (n : ℕ) (x : Jet (model J)) (hx : (H (model J)).level n x) :
    (H (J i)).level n (split J i x) := by
  have h : (raw (model J)).level n ((raw (model J)).encode x) :=
    (raw (model J)).encode_level hx
  apply (raw (J i)).decode_level
  unfold Raw.level
  refine keys (J i) ?_ ?_
  · intro hn
    rw [show (raw (J i)).w _ = _ from weight_key (J i) none] at hn
    change clock _ (pack _ _ _) = _
    rw [clock_pack]
    exact h (key _ none) (by rw [show (raw _).w _ = _ from weight_key (model J) none];exact hn)
  intro j k hk
  let j' := Interleaved.key J i j
  have hw : (model J).w j' = (J i).w j := Interleaved.weight_key J i j
  let k' : Fin ((model J).w j') := ⟨k.val,by rw [hw];exact k.isLt⟩
  change terms _ (pack _ _ _) j k = 0
  rw [terms_pack]
  change coeff (fun t => value (model J) ((raw (model J)).encode x) t j') k'.val = 0
  rw [recover]
  apply h
  change weight _ _ < _ at hk ⊢
  rw [weight_key,wt] at hk ⊢
  change (model J).w j' - k.val < n
  rw [hw]
  exact hk

def embed : (H (model J)).Hom (joint J) where
  toFun x := Interleaved.pack (parts J) (fun i => split J i x)
  mul x y := by
    apply Interleaved.ext_read (parts J)
    intro i
    rw [Interleaved.read_pack,Interleaved.read_mul,Interleaved.read_pack,Interleaved.read_pack]
    exact split_mul J i x y
  level n x hx := by
    refine Interleaved.all_keys (parts J) ?_
    intro i j hj
    rw [Interleaved.pack_key]
    exact split_level J i n x hx j (by simpa only [joint,model,Interleaved.weight_key] using hj)
  lattice x hx := by
    apply (Interleaved.integral_iff (parts J) _).mpr
    intro i
    rw [Interleaved.read_pack]
    exact split_lattice J i hx

#print axioms embed
end Cyclic.Orders.Nil.Units.Clock
end
