import OrdersUnitsIntegration

noncomputable section
namespace Cyclic.Orders.Nil.Units.Integration
open Filter Topology
set_option autoImplicit false
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (D : Integration E H) (S : Submodule ℝ E)
  (hs : ∀ x ∈ S, ∀ y ∈ S, D.br x y ∈ S)

def ClosedAt (n : ℕ) := ∀ x ∈ S, ∀ y ∈ S ⊓ D.layer n, D.exp.symm (D.exp x * D.exp y) ∈ S

def subgroup (n : ℕ) (h : D.ClosedAt S n) : Subgroup H where
  carrier := {g | D.exp.symm g ∈ S ⊓ D.layer n}
  one_mem' := by rw [Set.mem_ofPred,← D.zero,D.exp.symm_apply_apply]; exact Submodule.zero_mem _
  inv_mem' := by
    rintro g hg
    obtain ⟨x,rfl⟩ := D.exp.surjective g
    rw [Set.mem_ofPred,D.exp.symm_apply_apply] at hg
    rw [Set.mem_ofPred,← D.neg,D.exp.symm_apply_apply]
    exact Submodule.neg_mem _ hg
  mul_mem' := by
    intro g k hg hk
    obtain ⟨x,rfl⟩ := D.exp.surjective g
    obtain ⟨y,rfl⟩ := D.exp.surjective k
    rw [Set.mem_ofPred,D.exp.symm_apply_apply] at hg hk
    exact ⟨h x hg.1 y hk,D.mul n x hg.2 y hk.2⟩

omit [IsTopologicalGroup H] [FiniteDimensional ℝ E] in
lemma exp_mem (n : ℕ) (h : D.ClosedAt S n) (x : E) :
    D.exp x ∈ D.subgroup S n h ↔ x ∈ S ⊓ D.layer n := by
  change D.exp.symm (D.exp x) ∈ S ⊓ D.layer n ↔ _
  rw [D.exp.symm_apply_apply]

omit [IsTopologicalGroup H] in
lemma closed (n : ℕ) (h : D.ClosedAt S n) : IsClosed (D.subgroup S n h : Set H) :=
  (S ⊓ D.layer n).closed_of_finiteDimensional.preimage D.exp.symm.continuous

include hs

omit [IsTopologicalGroup H] in
lemma normalize (n : ℕ) (h : D.ClosedAt S n) (x : E) (hx : x ∈ S) (a : ℕ)
    (g : H) (hg : g ∈ D.subgroup S n h) :
    (D.exp x ^ a)⁻¹ * g * D.exp x ^ a ∈ D.subgroup S n h := by
  obtain ⟨y,rfl⟩ := D.exp.surjective g
  rw [D.exp_mem] at hg
  have hh := D.adj_sub S hs _ (S.neg_mem (S.smul_mem (a:ℝ) hx)) n y hg.1 hg.2
  have he : D.adj (-((a:ℝ) • x)) y ∈ S ⊓ D.layer n := by
    have he' : D.adj (-((a:ℝ) • x)) y - y ∈ S ⊓ D.layer n :=
      ⟨hh.1,D.anti (Nat.le_succ n) hh.2⟩
    simpa only [sub_add_cancel] using (S ⊓ D.layer n).add_mem he' hg
  rw [← D.exp_mem S n h,D.adj_exp,D.neg,inv_inv,D.nat] at he
  exact he

lemma add_mod (n : ℕ) (h : D.ClosedAt S n) (x : E) (hx : x ∈ S)
    {y : E} (hy : y ∈ S ⊓ D.layer n) :
    (D.exp x)⁻¹ * D.exp (x+y) ∈ D.subgroup S n h := by
  let K := D.subgroup S n h
  refine (D.closed S n h).mem_of_tendsto (tendsto_const_nhds.mul (D.trotter x y)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with a ha
  let u := (a:ℝ)⁻¹ • x
  let v := (a:ℝ)⁻¹ • y
  have hu := S.smul_mem (a:ℝ)⁻¹ hx
  have hv := (S ⊓ D.layer n).smul_mem (a:ℝ)⁻¹ hy
  have hb : D.exp v ∈ K := (D.exp_mem S n h _).mpr hv
  have he : D.exp u ^ a = D.exp x := by
    rw [← D.nat,smul_inv_smul₀ (by positivity : (a:ℝ) ≠ 0)]
  have hw := pow_mod K (D.exp u) (D.exp v) (D.normalize S hs n h v hv.1)
    (fun j => K.mul_mem (K.inv_mem hb) (D.normalize S hs n h u hu j _ hb)) a
  have hh := K.mul_mem (K.pow_mem hb a) hw
  rw [he,mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at hh
  exact hh

lemma descend (n : ℕ) (h : D.ClosedAt S (n+1)) : D.ClosedAt S n := by
  intro x hx y hy
  let K := D.subgroup S (n+1) h
  have hc : (D.exp x * D.exp y)⁻¹ * D.exp (x+y) ∈ K := by
    refine (D.closed S (n+1) h).mem_of_tendsto
      (tendsto_const_nhds.mul (D.trotter x y)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with a ha
    let u := (a:ℝ)⁻¹ • x
    let v := (a:ℝ)⁻¹ • y
    have hu : u ∈ S := S.smul_mem _ hx
    have hv : v ∈ S ⊓ D.layer n := (S ⊓ D.layer n).smul_mem _ hy
    have he (w : E) : D.exp ((a:ℝ)⁻¹ • w) ^ a = D.exp w := by
      rw [← D.nat,smul_inv_smul₀ (by positivity : (a:ℝ) ≠ 0)]
    change (D.exp x * D.exp y)⁻¹ * (D.exp u * D.exp v)^a ∈ K
    rw [← he x,← he y]
    apply pow_mod K (D.exp u) (D.exp v) (D.normalize S hs _ h v hv.1) _ a
    intro j
    have ha' := D.adj_sub S hs _ (S.neg_mem (S.smul_mem (j:ℝ) hu)) n v hv.1 hv.2
    have hb := D.add_mod S hs _ h v hv.1 ha'
    rw [add_sub_cancel,D.adj_exp,D.neg,inv_inv,D.nat] at hb
    exact hb
  have hk := K.inv_mem hc
  obtain ⟨z,hz⟩ := D.exp.surjective ((D.exp x * D.exp y)⁻¹ * D.exp (x+y))⁻¹
  rw [← hz] at hk
  have hh := h (x+y) (S.add_mem hx hy.1) z ((D.exp_mem S _ h z).mp hk)
  rw [hz,mul_inv_rev,inv_inv,mul_inv_cancel_left] at hh
  exact hh

theorem integrate {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    D.exp.symm (D.exp x * D.exp y) ∈ S := by
  obtain ⟨k,hk⟩ := D.finite
  have aux (m i : ℕ) (h : k ≤ m+i) : D.ClosedAt S i := by
    induction m generalizing i with
    | zero =>
      intro a ha b hb
      rw [hk i (by omega) b hb.2,D.zero,mul_one,D.exp.symm_apply_apply]
      exact ha
    | succ m ih => exact D.descend S hs i (ih (i+1) (by omega))
  exact aux k 1 (by omega) x hx y ⟨hy,D.base y⟩

#print axioms integrate
end Cyclic.Orders.Nil.Units.Integration
end
