import NetworkDilationGood

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {X : Type} [Fintype X] {K j : ℕ} {D : Finset V}

omit [Fintype H] in
lemma dil_double (f : H → V) (q : ℕ) (x : H) :
    dil (2*q) f x = (2:ℕ) • dil q f x + Cube.defect f (q • x) (q • x) := by
  simp only [dil,Cube.defect,mul_smul,two_smul]
  abel

omit [Fintype H] in
lemma dil_succ (f : H → V) (q : ℕ) (x : H) :
    dil (q+1) f x = dil q f x + Cube.defect f (q • x) x := by
  simp only [dil,Cube.defect,add_smul,one_smul]
  abel

omit [Fintype H] in
theorem chain (f : X → H → V) (a : X → H)
    (hf : ∀ x u v, Cube.defect (f x) u v ∈ D) (hD : D.card ≤ K) (hk : 0 < K)
    (hm : 0 < m) (h : m ≤ 2^j) :
    cnt (fun x => dil m (f x) (a x)) ≤ K^(2*j) := by
  induction j generalizing m with
  | zero =>
    rw [pow_zero] at h
    have h' : m = 1 := by omega
    simpa only [h',dil,one_smul,sub_self,mul_zero,pow_zero] using
      (cnt_const (X := X) (0:V))
  | succ j ih =>
    by_cases h₁ : m = 1
    · simp only [h₁,dil,one_smul,sub_self]
      exact (cnt_const _).trans (one_le_pow₀ hk)
    let q := m / 2
    rw [pow_succ] at h
    have hh := ih (m := q) (by unfold q; omega) (by unfold q; omega)
    have hc (u v : X → H) : cnt (fun x => Cube.defect (f x) (u x) (v x)) ≤ K :=
      (card_values _ D (fun _ => hf _ _ _)).trans hD
    have he : cnt (fun x => dil (2*q) (f x) (a x)) ≤ K^(2*j) * K := by
      simp only [dil_double]
      exact cnt_add (cnt_map (fun y => (2:ℕ) • y) hh) (hc _ _)
    rcases (show m = 2*q ∨ m = 2*q+1 by unfold q; omega) with h'|h'
    · rw [h']
      rw [← pow_succ] at he
      exact he.trans (Nat.pow_le_pow_right hk (by omega))
    · rw [h',show 2*(j+1)=2*j+1+1 by omega,pow_succ,pow_succ]
      simp only [dil_succ]
      exact cnt_add he (hc _ _)

lemma overlap {S : Finset H} (hs : Fintype.card H ≤ T*S.card) (h : H) :
    ∃ m, 0 < m ∧ m ≤ T ∧ ∃ a ∈ S, ∃ b ∈ S, m • h = a - b := by
  let f := fun z : Fin (T+1) × ↥S => z.1.val • h + z.2.val
  have he : Fintype.card H < Fintype.card (Fin (T+1) × ↥S) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.succ_mul]
    exact hs.trans_lt (Nat.lt_add_of_pos_right (dense_pos hs))
  obtain ⟨⟨i,a⟩,⟨j,b⟩,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f he
  change i.val • h + a.val = j.val • h + b.val at hij
  have hn : i.val ≠ j.val := by
    intro h'
    have e := Fin.ext h'
    subst j
    exact hne (Prod.ext rfl (Subtype.ext (add_left_cancel hij)))
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · refine ⟨j.val-i.val,by omega,by omega,a,a.property,b,b.property,?_⟩
    rw [sub_nsmul _ hlt.le]
    calc
      _ = j.val • h + b.val - b.val - i.val • h := by abel
      _ = _ := by rw [← hij]; abel
  · refine ⟨i.val-j.val,by omega,by omega,b,b.property,a,a.property,?_⟩
    rw [sub_nsmul _ hlt.le]
    calc
      _ = i.val • h + a.val - a.val - j.val • h := by abel
      _ = _ := by rw [hij]; abel

variable [Module ℚ V]

def Row (P : Read d V) (B : H → H → V) (L : ℕ) (h : H) :=
  ∃ β : H →+ Tor d, cnt (fun x => B h x - P (rep (β x))) ≤ L

def extendRange (K j L d : ℕ) := (K^(2*j)*K*(L*L)) * (2*(2+2^j)+1)^d

theorem extend_rows (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hlarge : 2^j < p) {S : Finset H} (hs : Fintype.card H ≤ 2^j*S.card)
    (P : Read d V) (B : H → H → V) (hdef : ∀ x a b, Cube.defect (fun y => B y x) a b ∈ D)
    (hD : D.card ≤ K) (hk : 0 < K) {L : ℕ}
    (h : ∀ a ∈ S, Row P B L a) (t : H) : Row P B (extendRange K j L d) t := by
  obtain ⟨m,hm,hm',a,ha,b,hb,e⟩ := overlap hs t
  obtain ⟨α,hα⟩ := h _ ha
  obtain ⟨β,hβ⟩ := h _ hb
  let z := fun x => rep (α x) - rep (β x)
  have hr (x : H) : res d (z x) = (α-β) x := by simp only [z,map_sub,res_rep,AddMonoidHom.sub_apply]
  have hz (x : H) : Bound ((2:ℕ):ℚ) (z x) := by
    exact ((rep_bound (α x)).sub (rep_bound (β x))).mono (by norm_num)
  let f := fun x y => B y x
  have h₁ := chain f (fun _ => t) hdef hD hk hm hm'
  have h₂ := (card_values (fun x => Cube.defect (f x) (m • t) b) D
    (fun x => hdef x _ _)).trans hD
  have h₃ := cnt_add (cnt_add h₁ h₂) (cnt_sub hα hβ)
  have h₄ : cnt (fun x => m • B t x - P (z x)) ≤ K^(2*j)*K*(L*L) := by
    apply le_trans _ h₃
    apply le_of_eq
    apply congrArg cnt
    funext x
    simp only [dil,f,Cube.defect,z,map_sub,e,sub_add_cancel]
    abel
  obtain ⟨γ,hγ⟩ := round_readout hp hann hm (hm'.trans_lt hlarge) _ z P _ hr hz h₄
  exact ⟨γ,hγ.trans (by unfold extendRange; gcongr)⟩

#print axioms chain
#print axioms extend_rows

end Cyclic.Network.Dilation
end
