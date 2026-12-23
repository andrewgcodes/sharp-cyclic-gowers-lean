import OrdersOrderedPack
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Counting Cube
namespace Graph
variable [AddCommGroup H] [Fintype H] [AddCommGroup V]

theorem prepare (B : Balls V) (S : H → Prop) (F : H → V)
    (hl : 1 ≤ l) (h : eps l * size H^3 ≤ num (B.inQuad S F)) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I)
      (a : I → H) (φ : I × I → J),
      Function.Injective a ∧ (∀ i, S (a i)) ∧ eps (5*l) * size H ≤ size I ∧
      size J ≤ 2^(40*l) * size I ∧
      (B.graph H).precise (fun i => (a i,F (a i))) φ 16 := by
  have hk : 2 ≤ (2:ℝ)^l := le_self_pow₀ (by norm_num) (by omega)
  obtain ⟨hS,hs,hq⟩ := B.domain_data S F (2^l) hk (by
    rw [eps,one_div,inv_mul_eq_div] at h;exact h)
  let X := Balls.xy (fun x : Subtype S => x.val) (fun x => F x.val)
  let π : H × V →+ H := AddMonoidHom.fst H V
  have hh : eps l * size (Subtype S)^3 ≤ (B.graph H).energy X := by
    rw [eps,one_div,inv_mul_eq_div]
    exact hq.trans (B.graph_energy _ _).ge
  obtain ⟨P,J,hJ,φ,hp,hj,hφ⟩ :=
    (B.graph H).make_codes X π (fun h => h.1) Subtype.val_injective _ (eps_pos _) hh
  have hp' : eps (5*l) * size H ≤ size (Subtype P) := by
    rw [Balls.subsize]
    have hv : eps (5*l) ≤ eps l * eps l / 8 := by
      rw [← eps_add',show eps (l+l)/8 = eps (l+l+3) by rw [eps_add'];norm_num [eps];ring]
      exact eps_le (by omega)
    apply (mul_le_mul_of_nonneg_right hv (size_nonneg H)).trans
    apply le_trans _ hp
    rw [Balls.subsize]
    have he : eps l * size H ≤ num S := by rwa [eps,one_div,inv_mul_eq_div]
    linarith only [mul_le_mul_of_nonneg_left he (eps_pos l).le]
  have hp0 : 0 < size (Subtype P) := (mul_pos (eps_pos _) (size_pos _)).trans_le hp'
  have hn : Nonempty (Subtype P) := by
    rw [size] at hp0
    exact Fintype.card_pos_iff.mp (by exact_mod_cast hp0)
  refine ⟨Subtype P,J,inferInstance,hJ,hn,fun i => i.val.val,φ,
    Subtype.val_injective.comp Subtype.val_injective,fun i => i.val.property,hp',?_,hφ⟩
  have hc : eps l * size (Subtype S)/8 ≤ size (Subtype P) := by rw [Balls.subsize P];exact hp
  have h1 : size J * eps (l*9+l+3) ≤ size (Subtype P) * (2:ℝ)^23 := by
    rw [eps_add',eps_add', eps_pow]
    norm_num [show eps 3 = 1/8 by norm_num [eps]]
    linarith only [mul_le_mul_of_nonneg_right hj (eps_pos l).le,hc]
  have h2 : size J * eps (40*l) ≤ size (Subtype P) := by
    have ht := mul_le_mul_of_nonneg_right h1 (eps_pos 23).le
    rw [mul_assoc,← eps_add',mul_assoc,show (2:ℝ)^23 * eps 23 = 1 by norm_num [eps],mul_one] at ht
    exact (mul_le_mul_of_nonneg_left (eps_le (by omega)) (size_nonneg _)).trans ht
  rwa [eps,mul_one_div,div_le_iff₀ (by positivity),mul_comm (size (Subtype P))] at h2

theorem model (B : Balls V) (S : H → Prop) (F : H → V)
    (hl : 1 ≤ l) (h : eps l * size H^3 ≤ num (B.inQuad S F)) :
    ∃ G : H → V, (∀ t, ∃ p q b, S p ∧ S q ∧ S b ∧ G t = F p - F q + F b) ∧
      eps (6*l) ≤ pr (fun t => S t ∧ G t = F t) ∧
      ∃ R : Ordered.Idx (600*l) → H × H, ∀ t u, ∃ i,
        B.near 416 (defect G t u - defect G (R i).1 (R i).2) := by
  obtain ⟨I,J,hI,hJ,hn,a,φ,hi,hs,hI',hJ',hφ⟩ := prepare B S F hl h
  let X := fun i => (a i,F (a i))
  let C := B.graph H
  let π : H × V →+ H := AddMonoidHom.fst H V
  have hπ : C.reads π := fun h => h.1
  have hi' : Function.Injective (π ∘ X) := hi
  obtain ⟨P,hp,hP⟩ := clean φ hφ (density_bound hJ') (density_pos I (40*l)).le
  let T := fun x => ∃ i, P i ∧ a i = x
  have ht : eps (6*l) ≤ pr T := by
    rw [le_pr]
    have he : eps (6*l) ≤ eps (5*l) / 2 := by
      rw [show eps (5*l) / 2 = eps (5*l+1) by rw [eps_add'];norm_num [eps];ring]
      exact eps_le (by omega)
    have hu : num P ≤ num T := num_inj a (fun i h => ⟨i,h,rfl⟩) (fun _ _ _ _ h => hi h)
    linarith only [hu,hp,hI',mul_le_mul_of_nonneg_right he (size_nonneg H)]
  have hsub : ∀ x, T x → S x := by rintro _ ⟨i,_,rfl⟩; exact hs _
  obtain ⟨v,b,hb,hv⟩ := tag_cover ht
  choose k p q hpq using hv
  let G := fun t => F (p t) - F (q t) + F b
  refine ⟨G,fun t => ⟨p t,q t,b,hsub _ (hpq t).1,hsub _ (hpq t).2.1,hsub _ hb,rfl⟩,
    ht.trans (pr_mono ?_),?_⟩
  · intro t ht'
    obtain ⟨e1,e2⟩ := (hpq t).2.2.2 ht'
    exact ⟨hsub _ ht',by simp [G,e1,e2]⟩
  let Y := fun t => (t-v (k t),F (p t) - F (q t))
  have hy (t) : Rich C X (density I (40*l)) 2 (Y t) ∧
      Rich C X (density I (40*l)) 2 (-Y t) := by
    obtain ⟨i,hpi,ei⟩ := (hpq t).1
    obtain ⟨j,hqj,ej⟩ := (hpq t).2.1
    have he : Y t = X i - X j := by
      simp only [Y,X,Prod.mk_sub_mk,ei,ej]
      exact Prod.ext (by
        dsimp
        have hh := (hpq t).2.2.1
        exact sub_eq_sub_iff_add_eq_add.mpr (hh.trans (add_comm _ _))) rfl
    rw [he,neg_sub]
    exact ⟨hP i j hpi hqj,hP j i hqj hpi⟩
  let D := fun z : H × H => (Y z.1+Y z.2)+(-Y (z.1+z.2))
  have hd (z : H × H) : Rich C X (density I (40*l)) 6 (D z) :=
    ((hy z.1).1.add (hy z.2).1).add (hy _).2
  let K := fun z : H × H => (k z.1,k z.2,k (z.1+z.2))
  have hk : ∀ z w, K z = K w → π (D z) = π (D w) := by
    intro z w he
    simp only [K,Prod.mk.injEq] at he
    change (D z).1 = (D w).1
    simp only [D,Y,Prod.fst_add,Prod.fst_neg,he.1,he.2.1,he.2.2]
    abel
  have hsize : size (Ordered.Idx (6*l+1) × Ordered.Idx (6*l+1) × Ordered.Idx (6*l+1))
      ≤ 2^(21*l) := by
    simp only [size_prod,idx_size',← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨R,hR⟩ := pack π hπ hi' φ hφ hJ' D hd K hsize hk
  let j := 21*l + 40*l*(6+1) + (40*l+5)*6
  have hu : size (Ordered.Idx j) ≤ 2^(600*l) := by
    rw [idx_size']
    exact pow_le_pow_right₀ (by norm_num) (by unfold j; omega)
  obtain ⟨f,hf⟩ := decode hu
  refine ⟨fun i => R (f i),fun t u => ?_⟩
  obtain ⟨i,hi⟩ := hR (t,u)
  obtain ⟨w,hw⟩ := hf i
  refine ⟨w,?_⟩
  simp only [hw]
  change _ ∧ B.near 416 ((D (t,u)).2 - (D (R i)).2) at hi
  convert hi.2 using 1
  simp only [defect,G,D,Y,Prod.snd_add,Prod.snd_neg]
  abel

end Graph
end Cyclic.Orders.Ordered
end
