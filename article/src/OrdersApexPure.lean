import OrdersApexTorus
import OrdersPartnersSliceCut

/-! The two-step commutator rank at filtration length k.
The final linear bound on a restricted cross coefficient costs no
extra power because k is at least two. -/
noncomputable section
namespace Cyclic.Orders
open Sharp MeasureTheory
set_option autoImplicit false

namespace Toral

theorem pure_project_exact (k : ℕ) (hk : 2 ≤ k)
    (hsparse : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ f : X → X → ℂ,
        Measurable (Function.uncurry f) → (∀ a x, ‖f a x‖ ≤ 1) →
        (∀ a y, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Gowers.delta y (f a) x = c * Gowers.delta a (f y) x) →
        eps n ≤ (∫ a, ‖avg m k (f a)‖ ∂m) →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^(k-1) ∧
            eps (C*n) ≤ ∫ a, ∑' l, power m (i.comp K.torus) (f a) l ^ 2 ∂m := by
  obtain ⟨C,hC,hh⟩ := project_tower_exact 2 (k-2) (k-1) (fun j hj => by omega)
    (fun j hj => hsparse _ (by omega) (by omega))
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi f hf hb ht he
  have hstart : eps n ≤ score m i (Slices.stage f (2+(k-2))) := by
    rw [show 2+(k-2) = k by omega]
    refine he.trans ?_
    cases k with
    | zero => omega
    | succ j => exact Slices.start m i hi j hf hb
  obtain ⟨u,K,hK,hend⟩ := hh hn m hs i hi (fun j => Slices.stage f (2+j))
    (fun j _ => Slices.family hf hb ht (by omega))
    (fun j _ => Slices.stage_more (2+j) (by omega)) hstart
  exact ⟨u,K,hK,hend.trans_eq (Slices.finish m (i.comp K.torus) (hi.comp K.torus_measurable) hf hb)⟩

theorem pure_torus_exact (k : ℕ) (hk : 2 ≤ k)
    (hsparse : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ f : Torus d → Torus d → ℂ,
      Measurable (Function.uncurry f) → (∀ a x, ‖f a x‖ ≤ 1) →
      (∀ a y, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Gowers.delta y (f a) x = c * Gowers.delta a (f y) x) →
      eps n ≤ (∫ a, ‖avg (haar d) k (f a)‖ ∂haar d) →
        ∃ (u : ℕ) (K : Primitive d u), d-u ≤ C*n^(k-1) ∧
          eps (C*n) ≤ ∫ a, ∑' l, power (haar d) K.torus (f a) l ^ 2 ∂haar d := by
  obtain ⟨C,hC,h⟩ := pure_project_exact k hk hsparse
  refine ⟨C,hC,?_⟩
  intro n d hn f hf hb ht he
  exact h hn (haar d) (samples_haar d) (AddMonoidHom.id (Torus d)) measurable_id f hf hb ht he

#print axioms pure_torus_exact
end Toral

namespace Nil

theorem pure_rank_exact (k : ℕ) (hk : 2 ≤ k)
    (hsparse : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
      {θ : Z d → ℂ} {f : Vec d → ℂ}, 2 ≤ n → Twist.Conditions M B θ f →
      (∀ x, ‖f x‖ ≤ 1) →
      eps n ≤ (∫ a, ‖Toral.avg (haar d) k (Twist.row B f a)‖ ∂haar d) →
      M.rank ≤ C*n^(k-1) := by
  obtain ⟨A,hA,h⟩ := Toral.pure_torus_exact k hk hsparse
  obtain ⟨R,_,hr⟩ := projected_rank
  let C := 2*A + R*A
  have hAC : A ≤ C := by unfold C; omega
  refine ⟨C,hA.trans hAC,?_⟩
  intro n d M B θ f hn hf hb he
  obtain ⟨s,i,hs,hi⟩ := h hn (Twist.row B f) hf.row_measurable (Pure.row_unit B hb)
    (Pure.row_swap hf) he
  have ht := hn.trans (Nat.le_mul_of_pos_left n hA)
  calc
    M.rank ≤ 2*(d-s) + R*(A*n) := hr ht hf hb i hi
    _ ≤ 2*(A*n^(k-1)) + R*(A*n^(k-1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hs)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)))
    _ = C*n^(k-1) := by unfold C; ring

#print axioms pure_rank_exact
namespace Slice
open Module Sharp.Vertical

theorem mix_rank_exact (k : ℕ) (hk : 2 ≤ k)
    (hsparse : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n r : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
      {θ : Z r → ℂ} {F : Vertex (k+1) → Vec r → ℂ}, 2 ≤ n →
      (∀ w, Twist.Conditions M B θ (F w)) → (∀ w x, ‖F w x‖ ≤ 1) →
      eps n ≤ ‖mix (k+1) F‖ → M.rank ≤ C*n^(k-1) := by
  obtain ⟨C,hC,hr⟩ := pure_rank_exact k hk hsparse
  refine ⟨C,hC,?_⟩
  intro n r M B θ F hn hF hb he
  obtain ⟨w,hw⟩ := choose_diagonal (by omega) hF
  exact hr hn (hF w) (hb w) ((he.trans hw).trans (diagonal_le hk (hF w)))

theorem cut_from_mode_exact (k : ℕ) (hk : 2 ≤ k)
    (hsparse : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d n r : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}
      (A : Frame G N r) (χ : Z r) (F : G.Readout),
      2 ≤ n → (∀ x, ‖F x‖ ≤ 1) → G.CentralizesSecond U →
      (∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N) →
      eps n ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ →
      ∃ V ≤ U, finrank ℚ (VecQ d ⧸ V) ≤ finrank ℚ (VecQ d ⧸ U) + C*n^(k-1) ∧
        G.CommInto V U (A.ker χ) := by
  obtain ⟨C,hC,hr⟩ := mix_rank_exact k hk hsparse
  refine ⟨C,hC,?_⟩
  intro d n r G N U A χ F hn hf hc hu he
  obtain ⟨u⟩ := G.columns U
  have hne : ∃ z, A.mode F χ z ≠ 0 := by
    by_contra! hz
    have hzero : G.meanCube (k+1) (A.mode F χ) = 0 := by
      simp [Model.meanCube,Model.mixed,Model.productAt,hz]
    rw [hzero,norm_zero] at he
    exact (by unfold eps; positivity : 0 < eps n).not_ge he
  obtain ⟨M,B,θ,hM,V,hVU,hv,hk'⟩ := A.twist χ u hu F hne
  obtain ⟨q,_,hq⟩ := restrict hk A χ u F hc hu
  have hh := hr (F := fun w t => A.mode F χ (G.project (G.mul (q w)
      (G.exp (extendQ u.φ t))))) hn (fun w => hM (q w))
    (fun w t => A.action.mode_bound F hf χ _) (he.trans hq)
  exact ⟨V,hVU,hv.trans (Nat.add_le_add_left hh _),hk'⟩

#print axioms mix_rank_exact
#print axioms cut_from_mode_exact
end Slice
end Nil
end Cyclic.Orders
end
