import DenomReturnPalette
import DenomReturnExpansion

/-! Solving for the base point, with the remaining seven vertices
evaluated at fixed shifts. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G : Type} [AddCommGroup G] [Fintype G]

def rest {X : Type} [AddCommGroup X] (w : Idx → X) :=
  w (false,false,true) + (w (false,true,false) - w (false,true,true)) +
    ((w (true,false,false) - w (true,false,true)) -
      (w (true,true,false) - w (true,true,true)))

theorem solve_base {X : Type} [AddCommGroup X] (w : Idx → X) :
    w base = alt w + rest w := by
  unfold base alt rest
  abel

theorem rest_congr {X : Type} [AddCommGroup X] {w w' : Idx → X}
    (h : ∀ i, i ≠ base → w i = w' i) : rest w = rest w' := by
  unfold rest
  simp only [h _ (by decide : (false,false,true) ≠ base),
    h _ (by decide : (false,true,false) ≠ base),h _ (by decide : (false,true,true) ≠ base),
    h _ (by decide : (true,false,false) ≠ base),h _ (by decide : (true,false,true) ≠ base),
    h _ (by decide : (true,true,false) ≠ base),h _ (by decide : (true,true,true) ≠ base)]

theorem rest_add {X : Type} [AddCommGroup X] (w w' : Idx → X) :
    rest (fun i => w i + w' i) = rest w + rest w' := by
  simp only [rest,sub_eq_add_neg,neg_add,neg_neg]
  abel

theorem rest_frame {f : Idx → G → ℝ} (h : ∀ i, Frame m (f i)) :
    Frame (7*m) (fun u => rest (fun i => f i u)) := by
  rw [show 7*m=m+(m+m)+(m+m+(m+m)) by omega]
  exact ((h _).add ((h _).sub (h _))).add (((h _).sub (h _)).sub ((h _).sub (h _)))

theorem rest_expansion {f : Idx → J p j → ℝ} (h : ∀ i, Expansion m (f i)) :
    Expansion (7*m) (fun u => rest (fun i => f i u)) := by
  rw [show 7*m=m+(m+m)+(m+m+(m+m)) by omega]
  exact ((h _).add ((h _).sub (h _))).add (((h _).sub (h _)).sub ((h _).sub (h _)))



def gap (g g' : G → ℝ) (u : Box G) := g u.1 - rest (fun i => g' (vertex i u))

theorem frame_gap {g g' : G → ℝ} (h : Frame (5*l) (delta g))
    (hw : Frame l (fun z => g z - g' z)) : Frame (12*l) (gap g g') := by
  have hr := rest_frame (f := fun i u => g (vertex i u) - g' (vertex i u))
    (fun i => hw.pull (vertex i) (vertex_add _))
  rw [show 12*l=5*l+7*l by omega]
  convert h.add hr using 1
  funext u
  have he := solve_base (fun i => g (vertex i u))
  rw [vertex_base] at he
  change g u.1 = delta g u + _ at he
  rw [gap,he]
  simp only [rest,sub_eq_add_neg,neg_add,neg_neg]
  abel

def Few (m : ℕ) (f : G → ℝ) := len (values f) ≤ 2^m

variable {f g : G → ℝ}

omit [AddCommGroup G] in
theorem Few.add (h : Few a f) (h' : Few b g) : Few (a+b) (fun x => f x + g x) := by
  rw [Few,pow_add]
  have he : values (fun x => f x + g x) ⊆ values f + values g := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact add_mem_add (value_mem f x) (value_mem g x)
  exact (len_mono he).trans ((len_add _ _).trans
    (mul_le_mul h h' (len_nonneg _) (by positivity)))

omit [AddCommGroup G] in
theorem Few.sub (h : Few a f) (h' : Few b g) : Few (a+b) (fun x => f x - g x) := by
  rw [Few,pow_add]
  have he : values (fun x => f x - g x) ⊆ values f - values g := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact sub_mem_sub (value_mem f x) (value_mem g x)
  exact (len_mono he).trans ((len_sub _ _).trans
    (mul_le_mul h h' (len_nonneg _) (by positivity)))

omit [AddCommGroup G] in
theorem Few.pull (h : Few m f) (φ : G → G) : Few m (fun x => f (φ x)) := by
  apply le_trans _ h
  apply len_mono
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  exact value_mem _ _

omit [AddCommGroup G] in
theorem rest_few {f : Idx → G → ℝ} (h : ∀ i, Few m (f i)) :
    Few (7*m) (fun u => rest (fun i => f i u)) := by
  rw [show 7*m=m+(m+m)+(m+m+(m+m)) by omega]
  exact ((h _).add ((h _).sub (h _))).add (((h _).sub (h _)).sub ((h _).sub (h _)))

#print axioms frame_gap
#print axioms rest_expansion
end Cyclic.Denom.Return
end
