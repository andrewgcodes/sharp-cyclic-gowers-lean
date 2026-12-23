import OrdersDescentNearFourBox

/-! A logarithmic family of grids controls all samples. At every new
scale uniqueness resets the smallness bound to the original probe
error, so no factor is raised to the number of scales. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
set_option autoImplicit false
variable {s d B m : ℕ} {G : Nil.Model d} {C ε R : ℝ} {p q : Indices s → Vec d}

lemma grid_le (m : ℕ) (u : Nodes s) (i : Fin s) :
    |real (m • grid u) i| ≤ m*(3:ℝ) := by
  rw [real_scaled,Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [nodes,Nat.abs_cast]
  exact_mod_cast (show (u i).val ≤ 3 by omega)

lemma small {P : Vec s → Vec d} (hP : Cubic P) (hs : G.step ≤ 3)
    (hp : G.Polynomial p) (hq : G.Polynomial q) (hc : G.StepBound C)
    (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (ht : 16*C*(growth (3*B)^s * ε) < 1)
    (he : ∀ u, Sends G p q P (grid u)) (hb : ∀ u, ‖P (nodes u)‖ ≤ ε)
    (hw : ∀ u : Fin (m+1) × Nodes s, ∃ b,
      G.EquivMod (G.mul b (p (sites B m u))) (q (sites B m u)) ∧ ‖b‖ ≤ ε)
    (z : Indices s) (hz : ∀ i, |real z i| ≤ (B:ℝ)^m) :
    G.dist (p z) (q z) ≤ growth (3*B)^s * ε := by
  have hc1 := hc.one
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  let R := 3 * (B:ℝ)
  have hR : 3 ≤ R := by unfold R; linarith
  let e := growth R ^ s * ε
  have heε : ε ≤ e := le_mul_of_one_le_left hε (one_le_pow₀ (growth_one (by linarith)))
  have he0 : 0 ≤ e := hε.trans heε
  change 16*C*e < 1 at ht
  have hel : e ≤ 1/16 := by nlinarith [mul_le_mul_of_nonneg_right hc1 he0]
  have hec : 4*C*e ≤ 1 := by linarith
  have propagate (j : ℕ) (hj : ∀ u, ‖P (real (B^j • grid u))‖ ≤ ε)
      (x : Indices s) (hx : ∀ i, |real x i| ≤ ((B^j:ℕ):ℝ)*R) :
      Sends G p q P x ∧ ‖P (real x)‖ ≤ e := by
    have h1 : 1 ≤ ((B^j:ℕ):ℝ) := by rw [Nat.cast_pow]; exact one_le_pow₀ hB'
    have h3 := hR.trans (le_mul_of_one_le_left (by linarith : 0 ≤ R) h1)
    have bound := large_bound hP hR hε (by exact Nat.pow_pos hB : 0 < B^j) hj
    exact ⟨box hs hp hq hP h3 (fun w hw => (bound _ hw).trans hel) he x hx,bound _ hx⟩
  have gridSmall (j : ℕ) (hj : j ≤ m) : ∀ u, ‖P (real (B^j • grid u))‖ ≤ ε := by
    induction j with
    | zero => intro u; simpa [real_grid] using hb u
    | succ j ih =>
      intro u
      have hgrid (i : Fin s) : |real (B^(j+1) • grid u) i| ≤ ((B^j:ℕ):ℝ)*R := by
        refine (grid_le _ u i).trans_eq ?_
        rw [pow_succ,Nat.cast_mul]
        unfold R
        ring
      obtain ⟨hsend,hbound⟩ := propagate j (ih (by omega)) _ hgrid
      obtain ⟨b,hm,hb'⟩ := hw (⟨j+1,by omega⟩,u)
      have hEq := hc.unique hsend hm
        ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans hec)
        ((mul_le_mul_of_nonneg_left (hb'.trans heε) (by positivity)).trans hec)
      rwa [hEq]
  have hh (i : Fin s) : |real z i| ≤ ((B^m:ℕ):ℝ)*R := by
    rw [Nat.cast_pow]
    exact (hz i).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  obtain ⟨hsend,hbound⟩ := propagate m (gridSmall m le_rfl) z hh
  rw [G.dist_congr (.refl _) hsend.symm]
  exact (G.dist_step _ _).trans hbound

theorem interpolate (hs : G.step ≤ 3) (hp : G.Polynomial p) (hq : G.Polynomial q)
    (hc : G.StepBound C) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hw : ∀ u : Fin (m+1) × Nodes s, G.dist (p (sites B m u)) (q (sites B m u)) ≤ ε)
    (z : Indices s) (hz : ∀ i, |real z i| ≤ (B:ℝ)^m) :
    G.dist (p z) (q z) ≤ (32*C*growth (3*B)^s*C)*ε := by
  have hc1 := hc.one
  have he0 : 0 ≤ C*ε := by positivity
  have he := le_mul_of_one_le_left he0
    (one_le_pow₀ (growth_one (R:=3*B) (by positivity)) (n:=s))
  have he' := le_mul_of_one_le_left (he0.trans he) hc1
  by_cases ht : 16*C*(growth (3*B)^s * (C*ε)) < 1
  · have hsmall : C*ε < 1 := by linarith
    have h (u : Fin (m+1) × Nodes s) : ∃ b,
        G.EquivMod (G.mul b (p (sites B m u))) (q (sites B m u)) ∧ ‖b‖ ≤ C*ε := by
      have h₁ := mul_le_mul_of_nonneg_left (hw u) (by positivity : 0 ≤ C)
      obtain ⟨b,hb,hb'⟩ := hc.displacement (h₁.trans_lt hsmall)
      exact ⟨b,hb,hb'.trans h₁⟩
    choose v hv hv' using fun u => h (0,u)
    have heq (u : Nodes s) : sites B m (0,u) = grid u := by simp [sites]
    have hdr (u : Nodes s) : Sends G p q (tensor v) (grid u) := by
      rw [Sends,real_grid,tensor_nodes]
      simpa only [heq] using hv u
    have hbd (u : Nodes s) : ‖tensor v (nodes u)‖ ≤ C*ε := by rw [tensor_nodes]; exact hv' u
    refine (small (tensor_cubic v) hs hp hq hc hB he0 ht hdr hbd h z hz).trans ?_
    linarith
  apply (diameter G _ _).trans
  linarith only [ht]

#print axioms interpolate
end Cyclic.Orders.NearFour.Probe
end
