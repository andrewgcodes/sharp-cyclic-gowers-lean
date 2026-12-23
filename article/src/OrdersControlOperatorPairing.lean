import OrdersControlOperatorLifts
import OrdersCoordPairKernel

/-!
# Kernels for the intertwining operator and its adjoint

The two conditional readouts use conjugate multipliers. Their complex
pairings agree exactly, so taking absolute values or lowering the
correlation threshold is unnecessary.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open MeasureTheory
open scoped ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (a : Vec d) (Ψ : (H G).Readout)
  (f g A B : G.Readout)

def forward (z : (H G).Space) := Ψ z * f (translated G a z)

def reverse (z : (H G).Space) := conj (Ψ z) * A (fst G z)

lemma forward_continuous : Continuous (forward G a Ψ f) :=
  Ψ.continuous.mul (f.continuous.comp (lifts_translated G a).cont)

lemma reverse_continuous : Continuous (reverse G Ψ A) :=
  (Complex.continuous_conj.comp Ψ.continuous).mul (A.continuous.comp (fst_continuous G))

lemma forward_bound (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1) (z) :
    ‖forward G a Ψ f z‖ ≤ 1 := by
  rw [forward,norm_mul]
  exact mul_le_one₀ (hΨ z) (norm_nonneg _) (hf _)

lemma reverse_bound (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (hA : ∀ x, ‖A x‖ ≤ 1) (z) :
    ‖reverse G Ψ A z‖ ≤ 1 := by
  rw [reverse,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hΨ z) (norm_nonneg _) (hA _)

theorem forward_pairing (hg : Conditional G (H G).haar (fst G) (forward G a Ψ f) g)
    (D : G.Readout) :
    G.pairing D g = (H G).pairing
      (fun z => D (fst G z) * conj (f (G.leftAction a (snd G z)))) Ψ := by
  rw [hg D,Model.pairing]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [forward,translated,map_mul]
  ring

theorem adjoint_pairing (hg : Conditional G (H G).haar (fst G) (forward G a Ψ f) g)
    (hB : Conditional G (H G).haar (translated G a) (reverse G Ψ A) B) :
    G.pairing g A = G.pairing f B := by
  have hswap : G.pairing g A = conj (G.pairing A g) := by
    rw [Model.pairing,Model.pairing,← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by simp only [map_mul,Complex.conj_conj,mul_comm]
  rw [hswap,hg A,hB f,← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [map_mul,Complex.conj_conj,forward,reverse]
  ring

variable {L : Submodule ℚ (VecQ (dim G))} {J : Submodule ℚ (VecQ d)}

lemma forward_side (hI : (H G).invariantBy L Ψ)
    (x : Vec d) (hx : G.log x ∈ realSpace (N G L)) (z : (H G).Space) :
    forward G a Ψ f ((H G).leftAction (pack G x 0) z) = forward G a Ψ f z := by
  obtain ⟨hx',hl⟩ := (log_mem_N G L x).mp hx
  rw [forward,forward,hI _ hl,translated,translated,snd_action,
    pack_right G (y := 0) hx',action_zero]

lemma reverse_diag (hL : (H G).ideal L) (hI : (H G).invariantBy L Ψ) (hJ : G.ideal J)
    (hA : G.invariantBy J A)
    (x : Vec d) (hx : G.log x ∈ realSpace (J ⊓ K G L)) (z : (H G).Space) :
    reverse G Ψ A ((H G).leftAction ((diag G).toFun (transport G a x)) z) =
      reverse G Ψ A z := by
  have ht := transport_log G (hJ.inf (K_ideal G L hL)) a hx
  rw [realSpace_inf,Submodule.mem_inf] at ht
  rw [reverse,reverse,fst_action,diag_left,hA _ ht.1,hI _ ((log_mem_K G L _).mp ht.2)]

#print axioms forward_pairing
#print axioms adjoint_pairing
#print axioms forward_side
#print axioms reverse_diag
end Cyclic.Orders.Nil.Pair
