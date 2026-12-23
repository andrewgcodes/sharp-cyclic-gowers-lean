import OrdersControlReweightSamples
import OrdersControlReweightWord

/-! Closure on each finite set of nodes gives weighted degree on the
whole real space. The number of nodes may depend on the dilated line,
so no prior degree bound after changing coordinates is needed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight
set_option autoImplicit false
variable {d s l : ℕ} {P : ℕ → Submodule ℚ (VecQ d)}

namespace Samples
variable (B : Chart P s) (G : Model d)

def space (l : ℕ) : Submodule ℝ (Vec (D d l)) where
  carrier := {x | ∃ a : ℝ → Vec d, (∀ i, Period.uni.deg (B.w i) (fun t => a t i)) ∧
    ∀ j : Fin l, a j.val = B.toBasis (atNode G j x)}
  zero_mem' := ⟨fun _ => 0,fun _ => Period.uni.const _,fun j => by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    exact ⟨fun t => a t + b t,fun i => Period.uni.add (ha i) (hb i),
      fun j => by simp only [he,hf,map_add]⟩
  smul_mem' := by
    rintro r x ⟨a,ha,he⟩
    exact ⟨fun t => r • a t,fun i => Period.uni.scale r (ha i),
      fun j => by simp only [he,map_smul]⟩

lemma sample_mem (l : ℕ) (x : Vec d) : sample G B l x ∈ space B G l := by
  refine ⟨dilate B.w x,fun i => ?_,fun j => ?_⟩
  · simpa only [dilate,id_eq,mul_comm (x i)] using
      Period.uni.scale (x i) (Period.uni.pow Period.uni_id (B.w i))
  rw [at_sample,B.to_from];rfl

lemma bracket_closed (h : Chart.Graded (P := P) G)
    (x : Vec (D d l)) (hx : x ∈ space B G l) (y : Vec (D d l)) (hy : y ∈ space B G l) :
    extendC (group G l).bracketQ x y ∈ space B G l := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  refine ⟨fun t => B.bracket G (a t) (b t),B.bracket_degree G h ha hb,fun j => ?_⟩
  simp only [at_bracket,he,hf,Chart.bracket,B.from_to]

end Samples

/-- Closure under the logarithmic group law for every real Lie
subalgebra. Applying this to finite products suffices here. -/
def BCHClosure : Prop :=
  ∀ {e : ℕ} (J : Model e) {W : Submodule ℝ (Vec e)},
    (∀ x ∈ W, ∀ y ∈ W, extendC J.bracketQ x y ∈ W) →
    ∀ {x y}, x ∈ W → y ∈ W → J.logMul x y ∈ W

namespace Chart
open Samples
variable (B : Chart P s) (G : Model d) (h : Graded (P := P) G)

include h in
theorem word_law (hc : BCHClosure) (i : Fin d) :
    Sharp.Balance.Word B.w (B.w i) (fun x y => B.op G x y i) := by
  apply word_of_samples B.w (B.polynomial G i)
  intro x y l
  have hs := hc (group G l) (W := space B G l)
    (bracket_closed B G h) (sample_mem B G l x) (sample_mem B G l y)
  obtain ⟨a,ha,he⟩ := hs
  refine ⟨fun t => a t i,ha i,fun j => ?_⟩
  simp only [he,at_logMul,at_sample]
  rfl

include h in
theorem cross_law (hc : BCHClosure) (i : Fin d) :
    Cross B.w (B.w i) (fun x y => B.op G x y i - (x i+y i)) := by
  simpa only [op_zero,zero_op,Pi.zero_apply,add_zero] using (B.word_law G h hc i).mixed

#print axioms Samples.bracket_closed
#print axioms cross_law
end Chart
end Cyclic.Orders.Nil.Reweight
