import OrdersDescentNearFourFamily

/-! Two affine families per occurrence suffice for the full tree.
The coordinate assigned to the head is indexed by the length of
the remaining list. All lower indices remain free for the children. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
open Gowers.Glue (X DistFn)
set_option autoImplicit false
variable {p k n N M : ℕ} {δ L : ℝ}

def Family.start (p k : ℕ) : Family p k :=
  ⟨AddMonoidHom.id _,0,0⟩

lemma Family.start_arg (x : X p k) (z) : (start p k).arg x z = x := by
  simp [arg,start]

def Family.Free (F : Family p k) (n : ℕ) :=
  ∀ x z (i : Fin 3), i.val < n → ∀ b, F.arg x (Function.update z i b) = F.arg x z

def Family.child (F : Family p k) (a : Frame p k) (i : Fin 3) : Family p k where
  live := {
    toFun := fun x => Function.update (F.live x) a.i 0
    map_zero' := by ext j; by_cases h : j = a.i <;> simp [h]
    map_add' := by intro x y; ext j; by_cases h : j = a.i <;> simp [h] }
  base := Function.update F.base a.i a.c
  shift := {
    toFun := fun z => Function.update (F.shift z) a.i ((z i : ZMod p)*a.v)
    map_zero' := by ext j; by_cases h : j = a.i <;> simp [h]
    map_add' := by intro x y; ext j; by_cases h : j = a.i <;> simp [h,add_mul] }

lemma Family.child_arg (F : Family p k) (a : Frame p k) (i : Fin 3) (x : X p k) (z) :
    (F.child a i).arg x z = Function.update (F.arg x z) a.i (a.c + (z i : ZMod p)*a.v) := by
  ext j
  by_cases h : j = a.i <;> simp [arg,child,h]

lemma Family.Free.child {F : Family p k} (hf : F.Free (n+1)) (a : Frame p k)
    (hn : n < 3) : (F.child a ⟨n,hn⟩).Free n := by
  intro x z i hi b
  have he : (⟨n,hn⟩ : Fin 3) ≠ i := by intro h; simp [← h] at hi
  rw [Family.child_arg,Family.child_arg,hf x z i (by omega) b,Function.update_of_ne he]

lemma Family.Free.replace {F : Family p k} (hf : F.Free (n+1)) (a : Frame p k)
    (hn : n < 3) (x z) (l : Fin a.T) :
    (F.child a ⟨n,hn⟩).arg x (Function.update z ⟨n,hn⟩ (l.val:ℤ)) =
      replace a l (F.arg x z) := by
  rw [Family.child_arg,hf _ _ _ (by simp),Function.update_self,Int.cast_natCast]
  rfl

def InRange (M : ℕ) (z : Indices 3) := ∀ i, |real z i| ≤ (M:ℝ)

lemma InRange.update {z : Indices 3} (hz : InRange M z)
    (i : Fin 3) {a : Frame p k} (l : Fin a.T) (ha : a.T ≤ M) :
    InRange M (Function.update z i (l.val:ℤ)) := by
  intro j
  by_cases he : j = i
  · rw [real,he,Function.update_self,Int.cast_natCast,Nat.abs_cast]
    exact_mod_cast l.isLt.le.trans ha
  simp only [real,Function.update_of_ne he]
  exact hz j

def Covers (N M : ℕ) (L : ℝ) (ρ : DistFn p k) :=
  ∀ F : Family p k, ∃ W : Factor p k N, ∀ x y z, InRange M z →
    ρ (F.arg x z) (F.arg y z) ≤ L * W.dist x y

theorem traverse (hL : 0 ≤ L) (q : List (Frame p k)) (hq : q.length ≤ 3)
    (hc : ∀ a ∈ q, Covers N M L a.ρ ∧ a.T ≤ M)
    (F : Family p k) (hf : F.Free q.length) :
    ∃ W : Fin (2*q.length) → Factor p k N,
      ∀ x y δ, (∀ i, (W i).dist x y ≤ δ) →
      ∀ z, InRange M z → near (L*δ) q (F.arg x z) (F.arg y z) := by
  induction q generalizing F with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact ⟨Fin.elim0,fun _ _ _ _ _ _ => trivial⟩
  | cons a q ih =>
    rw [List.length_cons] at hf hq
    have hn : q.length < 3 := hq
    obtain ⟨h₁,h₂⟩ := hc a (List.mem_cons_self ..)
    obtain ⟨W₀,hw⟩ := h₁ F
    obtain ⟨W₁,hv⟩ := h₁ (F.child a ⟨_,hn⟩)
    obtain ⟨W,ht⟩ := ih hn.le (fun b hb => hc b (List.mem_cons_of_mem _ hb))
      _ (hf.child a hn)
    rw [List.length_cons,Nat.mul_succ]
    refine ⟨Fin.cons W₀ (Fin.cons W₁ W),?_⟩
    intro x y δ hδ z hz
    have hw₀ : W₀.dist x y ≤ δ := by simpa using hδ 0
    have hw₁ : W₁.dist x y ≤ δ := by simpa using hδ (Fin.succ 0)
    have hw₂ (i) : (W i).dist x y ≤ δ := by simpa using hδ (Fin.succ (Fin.succ i))
    refine ⟨(hw _ _ _ hz).trans (mul_le_mul_of_nonneg_left hw₀ hL),fun l => ?_⟩
    have hr := hz.update ⟨_,hn⟩ l h₂
    rw [← hf.replace a hn x z l,← hf.replace a hn y z l]
    exact ⟨(hv _ _ _ hr).trans (mul_le_mul_of_nonneg_left hw₁ hL),ht x y δ hw₂ _ hr⟩

theorem parallel {D : DistFn p k → Prop} {g : X p k → ℝ} {A : ℝ}
    (hL : 0 ≤ L) (hk : k ≤ 3)
    (hc : ∀ ρ, D ρ → Covers N M L ρ) (hg : arrays D M A g) :
    Parallel p k N (A*L) g := by
  obtain ⟨q,hq,ha,he⟩ := hg
  have aux := traverse hL q (hq.le.trans hk)
    (fun a h => ⟨hc a.ρ (ha a h).1,(ha a h).2.2⟩)
    (Family.start p k) (fun x z i _ b => by simp [Family.start_arg])
  rw [hq] at aux
  obtain ⟨W,hW⟩ := aux
  refine ⟨fun i => (W i).r,fun i => (W i).s,fun i => (W i).m,fun i => (W i).inst,
    fun i => (W i).size,fun i => (W i).path,fun i => (W i).poly,?_⟩
  intro x y δ hδ h
  have ha' := hW x y δ h 0 (by intro i; simp [real])
  rw [Family.start_arg,Family.start_arg] at ha'
  rw [mul_assoc]
  exact he _ _ _ (mul_nonneg hL hδ) ha'

#print axioms traverse
#print axioms parallel
end Cyclic.Orders.NearFour.Probe
end
