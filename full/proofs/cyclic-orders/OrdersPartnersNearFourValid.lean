import OrdersPartnersNearFourCost

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

open Law.Side
variable {Ω : Type} [Fintype Ω]

def pick (p : Law ω) (Q R : ω → Law G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) := (draw p Q R N u).post (request T)

def both (p : Law ω) (Q R R' : ω → Law G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G) : Law (Both ω G σ) :=
  p.parallel (pick p Q R N u T ∘ (S ⊗ᵥ T)) (pick p Q R' N u T ∘ (Sp ⊗ᵥ T))

structure Valid (p : Law ω) (Q R : ω → Law G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S : ω → G) (q : Law Ω) (o : Ω → ω) (L : Ω → Side ω G σ) : Prop where
  distrib : q.map L = draw p Q R N u
  matchReq : ∀ i, 0 < q.mass i → request T (L i) = (S (o i), T (o i))

variable (p : Law ω) (Q R R' : ω → Law G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G)

omit [AddCommGroup G] in
theorem both_valid (h : Sim p T S R) (hp : Sim p T Sp R') :
    let q := both p Q R R' N u T S Sp
    Valid p Q R N u T S q base left ∧ Valid p Q R' N u T Sp q base right := by
  let q := both p Q R R' N u T S Sp
  let B := draw p Q R N u
  let B' := draw p Q R' N u
  let l := pick p Q R N u T ∘ (S ⊗ᵥ T)
  let r := pick p Q R' N u T ∘ (Sp ⊗ᵥ T)
  have hl : p.map (S ⊗ᵥ T) = B.map (request T) := h.trans (draw_total p T Q R N u).symm
  have hr : p.map (Sp ⊗ᵥ T) = B'.map (request T) := hp.trans (draw_total p T Q R' N u).symm
  constructor
  · constructor
    · have e : q.map left = p.bind l := by
        apply avg_ext
        intro f
        simp [q,both,l,left]
      exact e.trans (posterior_map p B _ _ hl)
    · intro i hi
      obtain ⟨hi',hli,_⟩ := p.parallel_pos l r hi
      exact posterior_good p B _ _ hl hi' hli
  · constructor
    · have e : q.map right = p.bind r := by
        apply avg_ext
        intro f
        simp [q,both,r,right]
      exact e.trans (posterior_map p B' _ _ hr)
    · intro i hi
      obtain ⟨hi',_,hri⟩ := p.parallel_pos l r hi
      exact posterior_good p B' _ _ hr hi' hri

omit [AddCommGroup G] in
theorem both_info : (both p Q R R' N u T S Sp).CMI left right (T ∘ base)
    ≤ p.CMI S Sp T := p.CMI_parallel _ _ _ _ _
section
omit [AddCommGroup G]
variable {p Q R N u T S} {q : Law Ω} {o : Ω → ω} {L : Ω → Side ω G σ}

omit [Fintype τ] in
theorem Valid.time (h : Valid p Q R N u T S q o L) (i : Ω) (hi : 0 < q.mass i) :
    T (origin (L i)) = T (o i) := congrArg Prod.snd (h.matchReq i hi)

omit [Fintype τ] in
theorem Valid.total (h : Valid p Q R N u T S q o L) (i : Ω) (hi : 0 < q.mass i) :
    Side.total (L i) = S (o i) := congrArg Prod.fst (h.matchReq i hi)

omit [Fintype τ] in
theorem Valid.origin_map (h : Valid p Q R N u T S q o L) :
    q.map (origin ∘ L) = p := by
  rw [Law.map_comp,h.distrib]
  exact p.extend_fst _

theorem Valid.label_map (h : Valid p Q R N u T S q o L) (E : ω → ι) :
    q.map ((E ∘ origin ∘ L) ⊗ᵥ (T ∘ o)) = p.map (E ⊗ᵥ T) := by
  calc
    _ = q.map ((E ⊗ᵥ T) ∘ origin ∘ L) := by
      apply Law.map_congr
      intro i hi
      simp [pair,h.time i hi]
    _ = _ := by rw [Law.map_comp _ (origin ∘ L) (E ⊗ᵥ T),h.origin_map]

omit [Fintype τ] in
theorem Valid.noises (h : Valid p Q R N u T S q o L) :
    q.map (noiseA ∘ L) = N ∧ q.map (noiseB ∘ L) = N := by
  rw [Law.map_comp,Law.map_comp,h.distrib]
  exact draw_noise p Q R N u

theorem Valid.tape_info (h : Valid p Q R N u T S q o L) (E : ω → ι) :
    q.CMI (E ∘ origin ∘ L) (tape ∘ L) (T ∘ o) ≤ p.kI T u := by
  apply training_information _ _ _ _ _ _ _ E
  calc
    _ = q.map ((tape ⊗ᵥ ((E ⊗ᵥ T) ∘ origin)) ∘ L) := by
      apply Law.map_congr
      intro i hi
      simp [pair,h.time i hi]
    _ = _ := by rw [Law.map_comp,h.distrib,draw_tape]

theorem Valid.CKL (h : Valid p Q R N u T S q o L) (E : ω → ι) (r : Law ι) :
    q.CKL (E ∘ origin ∘ L) (T ∘ o) r = p.CKL E T r := by
  rw [CKL_joint,h.label_map,← CKL_joint]

omit [Fintype τ] in
theorem Valid.dominated (h : Valid p Q R N u T S q o L) (E : ω → ι) (r : Law ι)
    (he : p.dominated E r) : q.dominated (E ∘ origin ∘ L) r := by
  apply p.dominated_joint E r _ _ _ he
  rw [Law.map_comp,h.origin_map]



end
variable {p Q R N u T S} {q : Law Ω} {o : Ω → ω} {L : Ω → Side ω G σ}
theorem Valid.training (h : Valid p Q R N u T S q o L) {δ : ℝ}
    (hs : RegularSide δ Q R) (hq : 16 ≤ δ) (hg : Real.log (Fintype.card G) ≤ δ) :
    q.CMI (recA ∘ L) (recB ∘ L) ((tape ∘ L) ⊗ᵥ (T ∘ o)) ≤
      drop p T (test Q N) (test R N) u + 4/δ := by
  have hh := draw_training p T Q R N u hs hq hg
  dsimp only at hh
  rw [← h.distrib,CMI_map] at hh
  refine le_trans (le_of_eq ?_) hh
  have eq {A : Type} [Fintype A] (X : Ω → A) : q.cond X ((tape ∘ L) ⊗ᵥ (T ∘ o)) =
      q.cond X ((tape ⊗ᵥ (T ∘ origin)) ∘ L) := by
    unfold Law.cond ent
    congr 2 <;> apply Law.map_congr <;> intro i hi <;> simp [pair,h.time i hi]
  rw [CMI,CMI,eq,eq,eq]
#print axioms Valid.training

end Cyclic.Orders.NearFour.Kernel
end
