import OrdersDropStep
import OrdersOrderedBasic

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V I Z : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z] [Fintype I] [Nonempty I]
  {m r n l k t d D q N M : ℕ}

def Thin (T : Tab m r H U) (D : ℕ) : Prop :=
  ∃ S : Submodule ℚ U, finrank ℚ S ≤ D ∧ ∀ p x z, T p x z ∈ S

omit [AddCommGroup H] [Fintype H] in
lemma Thin.pair {T : Tab m r H U} {T' : Tab m r H Z} (h : Thin T D) (h' : Thin T' d) :
    Thin (fun p x z => (T p x z,T' p x z)) (D+d) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := h'
  let f := A.subtype.prodMap B.subtype
  refine ⟨f.range,f.finrank_range_le.trans ?_,fun p x z =>
    ⟨(⟨T p x z,hA p x z⟩,⟨T' p x z,hB p x z⟩),rfl⟩⟩
  rw [Module.finrank_prod]
  exact Nat.add_le_add ha hb

def Fit (l : ℕ) (L : V →ₗ[ℚ] V) (F : Tab m r H V) (T : Tab m r H U)
    (R : Submodule ℚ V) : Prop :=
  ∃ (f : U →ₗ[ℚ] V) (e : Tab m r H V), E m r l e ∧
    ∀ p x z, L (F p x z) - f (T p x z) - e p x z ∈ R

structure Pal (I U : Type) [Fintype I] [AddCommGroup U] [Module ℚ U]
    (F : H → Tab m r H V) (A : H → Prop) (L : V →ₗ[ℚ] V) (l D d : ℕ) where
  T : I → Tab m r H U
  count : Fintype.card I ≤ 2^l
  reg : ∀ i, B m r l (T i)
  thin : ∀ i, Thin (T i) D
  R : H → Submodule ℚ V
  small : ∀ a, finrank ℚ (R a) ≤ d
  fit : ∀ a, A a → ∃ i, Fit l L (F a) (T i) (R a)

structure Protos (F : H → Tab m r H V) (n q d : ℕ) where
  Q : Idx n → Tab m r H V
  reg : ∀ i, B m r n (Q i)
  thin : ∀ i, Thin (Q i) d
  err : ∀ a b, ∃ i, E m r q (F a + F b - F (a+b) - Q i)

variable {F : H → Tab m r H V} {A : H → Prop} {L : V →ₗ[ℚ] V}

omit [Fintype H] [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] in
lemma fitStep {a b : H} {Ta Tb Tc : Tab m r H U} {Q : Tab m r H V}
    {Ra Rb Rc R : Submodule ℚ V} {J G : V →ₗ[ℚ] V}
    (ha : Fit l L (F a) Ta Ra) (hb : Fit l L (F b) Tb Rb) (hc : Fit l L (F (a+b)) Tc Rc)
    (hQ : E m r q (F a + F b - F (a+b) - Q))
    (hj : ∀ x ∈ Rb, J x = 0) (hj' : ∀ x ∈ Rc, J x = 0)
    (hg : ∀ x ∈ Ra, (G-J) x ∈ R) :
    Fit (3*l+q) (G.comp L) (F a) (fun p x z => (Ta p x z,Tb p x z,Tc p x z,Q p x z)) R := by
  obtain ⟨ma,ea,hEa,he⟩ := ha
  obtain ⟨mb,eb,hEb,hf⟩ := hb
  obtain ⟨mc,ec,hEc,hg'⟩ := hc
  let f := ((G-J).comp ma).coprod
    ((-(J.comp mb)).coprod ((J.comp mc).coprod (J.comp L)))
  let e := (fun p x z => (G-J) (ea p x z)) +
    (fun p x z => J (L ((F a + F b - F (a+b) - Q) p x z) - eb p x z + ec p x z))
  refine ⟨f,e,((hEa.map (G-J)).add ((((hQ.map L).sub hEb).add hEc).map J)).mono
    (by omega),fun p x z => ?_⟩
  have heq := hg _ (he p x z)
  have hb' := hj _ (hf p x z)
  have hc' := hj' _ (hg' p x z)
  have hz (v : V) (h : v = 0) : v ∈ R := h.symm ▸ R.zero_mem
  convert R.add_mem (R.sub_mem heq (hz _ hb')) (hz _ hc') using 1
  simp only [f,e,LinearMap.coprod_apply,LinearMap.comp_apply,LinearMap.neg_apply,
    LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,map_sub,map_add]
  abel

abbrev Quartet (I : Type) (n : ℕ) := I × I × I × Idx n

omit [Fintype H] [Nonempty I] in
lemma update (p : Pal I U F A L l D d) (q₀ : Protos F n q k)
    (hn : n ≤ q) (A' : H → Prop) (G : V →ₗ[ℚ] V)
    (h : ∀ a, A' a → ∃ (b : H) (J : V →ₗ[ℚ] V) (R : Submodule ℚ V),
        A a ∧ A b ∧ A (a+b) ∧ finrank ℚ R ≤ d/N ∧
        (∀ x ∈ p.R b, J x = 0) ∧ (∀ x ∈ p.R (a+b), J x = 0) ∧
        ∀ x ∈ p.R a, (G-J) x ∈ R) :
    Nonempty (Pal (Quartet I n) (U × U × U × V) F A' (G.comp L)
      (3*l+q) (3*D+k) (d/N)) := by
  let T (i : Quartet I n) := fun y x z =>
    (p.T i.1 y x z,p.T i.2.1 y x z,p.T i.2.2.1 y x z,q₀.Q i.2.2.2 y x z)
  have h' (a : H) : ∃ R : Submodule ℚ V, finrank ℚ R ≤ d/N ∧
      (A' a → ∃ i, Fit (3*l+q) (G.comp L) (F a) (T i) R) := by
    by_cases ha : A' a
    · obtain ⟨b,J,R,ha',hb,hc,hR,hj,hj',hg⟩ := h a ha
      obtain ⟨i,hi⟩ := p.fit _ ha'
      obtain ⟨j,hj₁⟩ := p.fit _ hb
      obtain ⟨k,hk⟩ := p.fit _ hc
      obtain ⟨s,hs⟩ := q₀.err a b
      exact ⟨R,hR,fun _ => ⟨(i,j,k,s),fitStep hi hj₁ hk hs hj hj' hg⟩⟩
    · exact ⟨⊥,by simp,fun h => (ha h).elim⟩
  choose R hR hf using h'
  refine ⟨⟨T,?_,fun i => ?_,fun i => ?_,R,hR,hf⟩⟩
  · simp only [Quartet,Ordered.Idx,Fintype.card_prod,Fintype.card_fin]
    rw [show 3*l+q = l+(l+(l+q)) by omega,pow_add,pow_add,pow_add]
    have hi := p.count
    gcongr
    norm_num
  · exact ((p.reg i.1).prod ((p.reg i.2.1).prod
      ((p.reg i.2.2.1).prod (q₀.reg i.2.2.2)))).mono (by omega)
  · rw [show 3*D+k = D+(D+(D+k)) by omega]
    exact (p.thin i.1).pair ((p.thin i.2.1).pair
      ((p.thin i.2.2.1).pair (q₀.thin i.2.2.2)))

end Cyclic.Orders.Drop
end
