import ShortRankPartitionDefs

/-! Preserve the labels from the graph code in the passage from additive
energy to metric compression. The labels are extended to the ambient
group but only compared on the selected set. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short.Partition
open Balls Counting Cube
set_option autoImplicit false
variable {H V I : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {K : ℝ}

omit [AddCommGroup H] in
theorem transfer_sub [Fintype I] (e : I → H) (hi : Function.Injective e) (T : I → Prop) :
    ∃ S : H → Prop, num S = num T ∧ ∀ x, S x ↔ ∃ i, T i ∧ e i = x := by
  refine ⟨fun x => ∃ i, T i ∧ e i = x,?_,fun _ => Iff.rfl⟩
  unfold num
  rw [← card_image_of_injective (univ.filter T) hi]
  congr 2
  ext
  simp

theorem label_bound {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : b ≤ t)
    (hk : 2 ≤ K) (h : Real.log a ≤ Real.log b + 36 * Real.log K) :
    a ≤ K^36 * t := by
  have hk0 : 0 < K := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K^36))
  rw [mul_comm, ← Real.log_le_log_iff ha (by positivity),Real.log_mul hb.ne' (by positivity),
    Real.log_pow]
  norm_num
  exact h

theorem from_energy (B : Balls V) (A : H → Prop) (f : H → V)
    (hk : 2 ≤ K) (he : size H^3/K ≤ num (B.inQuad A f)) :
    ∃ (S : H → Prop) (x₀ : H) (T : Finset V) (Q : ℕ)
      (α : Type) (_ : Fintype α) (φ : H × H → α),
      (∀ x, S x → A x) ∧ Real.exp (-(72077*Real.log K))*size H ≤ num S ∧
      (Q:ℝ) ≤ (200000*(36*Real.log K + Real.log (len (values f))))^8000 ∧
      T.card ≤ Q ∧ size α ≤ K^36 * size H ∧
      (∀ x, S x → B.spans T (16*Q) (f x - f x₀)) ∧
      ∀ x y u v, S x → S y → S u → S v → φ (x,y) = φ (u,v) →
        x-y = u-v ∧ B.near 16 (f x - f y - (f u - f v)) := by
  obtain ⟨hne,ha,h⟩ := B.domain_data A f K hk he
  rw [← graph_energy] at h
  let π := AddMonoidHom.fst H V
  let τ := AddMonoidHom.snd H V
  let X := xy (fun i : Subtype A => i.val) (fun i => f i.val)
  have hπ : (B.graph H).reads π := fun hw => hw.1
  have hi : Function.Injective (π ∘ X) := Subtype.val_injective
  obtain ⟨D,hD,α,fin,φ,hsize,hcode,hφ⟩ := (B.graph H).lift_code π hπ X hi K hk h
  let e := fun i : Subtype D => i.val.val
  have hei : Function.Injective e := fun _ _ he => Subtype.ext (Subtype.ext he)
  let Y := fun i : Subtype D => X i.val
  let Z : Subtype D → values f := fun i => ⟨f (e i),value_mem _ _⟩
  have hZ : determines Z (τ ∘ Y) := fun _ _ hh => congrArg Subtype.val hh
  have hY : Function.Injective (π ∘ Y) := hei
  have hπ' : ((B.graph H).scaled 16).reads π := (B.graph H).scaled_reads π 16 hπ
  have hl : 1 ≤ 36*Real.log K := by linarith [Fourier.log_two hk]
  have hα : Nonempty α := Nonempty.map φ inferInstance
  have hb : size α ≤ K^36 * size H := by
    have hp : 0 < num D := (mul_pos (Real.exp_pos _) (size_pos _)).trans_le hsize
    have hu : num D ≤ size H := (num_le D).trans ((subsize A).le.trans (num_le A))
    exact label_bound (size_pos _) hp hu hk hcode
  rw [← subsize] at hcode
  obtain ⟨U,i₀,T,Q,hU,_,hQ,hT,_,hspan⟩ := ((B.graph H).scaled 16).plain (B.scaled 16)
    π hπ' τ (fun _ _ h => h.2) Y hY Z hZ φ hφ (36*Real.log K) hl hcode
  obtain ⟨S,hs,hm⟩ := transfer_sub e hei U
  let r := Function.invFun e
  have hr : Function.LeftInverse r e := Function.leftInverse_invFun hei
  let ψ := fun z : H × H => φ (r z.1,r z.2)
  rw [Fintype.card_coe] at hQ
  refine ⟨S,e i₀,T,Q,α,fin,ψ,?_,?_,hQ,hT,hb,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (hm x).mp hx
    exact i.val.property
  · rw [hs]
    have h₁ := sub_mass D U hsize hU
    obtain ⟨D',hd',_⟩ := transfer D U
    rw [← hd'] at h₁ ⊢
    exact final_size A K hk ha h₁
  · intro x hx
    obtain ⟨i,hu,rfl⟩ := (hm x).mp hx
    exact hspan i hu
  · intro x y u v hx hy hu hv heq
    obtain ⟨i,_,rfl⟩ := (hm x).mp hx
    obtain ⟨j,_,rfl⟩ := (hm y).mp hy
    obtain ⟨k,_,rfl⟩ := (hm u).mp hu
    obtain ⟨l,_,rfl⟩ := (hm v).mp hv
    change φ (r (e i),r (e j)) = φ (r (e k),r (e l)) at heq
    rw [hr i,hr j,hr k,hr l] at heq
    have hnear := hφ (i,j) (k,l) heq
    exact ⟨sub_eq_zero.mp hnear.1,hnear.2⟩

#print axioms from_energy
end Cyclic.Short.Partition
end
