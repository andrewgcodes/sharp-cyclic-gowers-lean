import OrdersDropPalette

/-! Bounded iteration of the output projection, followed by freezing a single
palette entry and restricting its codomain to its supporting subspace. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U I : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [Fintype I] [Nonempty I]
  {m r n l d t D N M K : ℕ} {F : H → Tab m r H V}

def mult : ℕ → ℕ
  | 0 => 1
  | k+1 => 3*mult k+1

def residual (d N : ℕ) : ℕ → ℕ
  | 0 => d
  | k+1 => residual d N k / N

lemma residual_bound (d N k : ℕ) : residual d N k * N^k ≤ d := by
  induction k with
  | zero => simp [residual]
  | succ k ih =>
    rw [residual,pow_succ',←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans ih

lemma iterate (P : Protos F n t D) (ht : n ≤ t) (hM : 0 < M) (hN : 0 < N)
    (R : H → Submodule ℚ V) (hr : ∀ a, finrank ℚ (R a) ≤ D)
    (he : ∀ a, ∃ e, E m r t e ∧ ∀ p x z, F a p x z - e p x z ∈ R a) (k : ℕ) :
    ∃ (L : V →ₗ[ℚ] V) (A : H → Prop),
      finrank ℚ (LinearMap.range (LinearMap.id-L)) ≤ k*(D*(12*M*N)) ∧
      pr (fun x => ¬ A x) ≤ (mult k:ℝ)/M ∧
      ∃ (I U : Type) (_ : Fintype I) (_ : Nonempty I) (_ : AddCommGroup U)
        (_ : Module ℚ U) (_ : FiniteDimensional ℚ U),
        Nonempty (Pal I U F A L (mult k*t) (mult k*D) (residual D N k)) := by
  induction k with
  | zero =>
    simp only [mult,residual,one_mul]
    refine ⟨LinearMap.id,fun _ => True,by simp,?_,Unit,V,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,
      ⟨⟨fun _ => 0,?_,fun _ => B.zero,fun _ => ⟨⊥,by simp,by simp⟩,R,hr,?_⟩⟩⟩
    · rw [pr_exp]; simp
    · simp; exact Nat.one_le_pow _ _ (by decide)
    · intro a _
      obtain ⟨e,hE,he'⟩ := he a
      exact ⟨(),0,e,hE,fun p x z => by simpa using he' p x z⟩
  | succ k ih =>
    obtain ⟨L,A,hL,hA,I,U,_,_,_,_,_,⟨p⟩⟩ := ih
    obtain ⟨G,A',hG,hA',hg⟩ := retreat p.R p.small hM hN A hA
    refine ⟨G.comp L,A', (composeCost _ _).trans ?_,hA'.trans ?_,
      Quartet I n,U × U × U × V,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,?_⟩
    · rw [Nat.succ_mul]
      refine Nat.add_le_add hL (hG.trans (Nat.mul_le_mul_right _ ?_))
      exact (Nat.le_mul_of_pos_right _ (pow_pos hN k)).trans (residual_bound _ _ _)
    · rw [mult]
      push_cast
      exact le_of_eq (by ring)
    · rw [residual,mult,add_mul,add_mul,one_mul,one_mul,mul_assoc,mul_assoc]
      exact update p P ht A' G hg

lemma start (ih : Lower m r K) (hn : 2 ≤ n) (F₀ : Tab (m+1) r H V) (hF : B (m+1) r n F₀) :
    let s := m+r+1
    let F := Ordered.slice F₀
    Nonempty (Protos F n ((K+1)*n) (K*n^s)) ∧
    ∃ R : H → Submodule ℚ V, (∀ a, finrank ℚ (R a) ≤ K*n^s) ∧
      ∀ a, ∃ e, E m r ((K+1)*n) e ∧ ∀ p x z, F a p x z - e p x z ∈ R a := by
  obtain ⟨h₀,P,hP,hd⟩ := B_succ.mp hF
  choose L hL hl using fun i => ih hn (P i) (hP i)
  choose G hG hg using fun a => ih hn _ (h₀ a)
  let Q := fun i p x z => (LinearMap.id-L i : V →ₗ[ℚ] V) (P i p x z)
  refine ⟨⟨⟨Q,fun i => (hP i).map _,fun i => ⟨_,hL i,fun p x z => ⟨_,rfl⟩⟩,?_⟩⟩,
    _,hG,fun a => ⟨_,(hg a).mono ?_,fun p x z => ⟨Ordered.slice F₀ a p x z,rfl⟩⟩⟩
  · intro a b
    obtain ⟨i,hi⟩ := hd a b
    refine ⟨i,?_⟩
    convert (hi.add (hl i)).mono (show n+K*n ≤ (K+1)*n by rw [add_mul,one_mul]; omega) using 1
    funext p x z
    simp only [Q,LinearMap.sub_apply,LinearMap.id_apply,Pi.add_apply,Pi.sub_apply]
    abel
  · rw [add_mul,one_mul]
    omega

omit [AddCommGroup H] [Fintype H] [FiniteDimensional ℚ U] in
lemma restrictInput (S : Submodule ℚ U) (T : Tab m r H U) (h : ∀ p x z, T p x z ∈ S) :
    ∃ g : U →ₗ[ℚ] S, ∀ p x z, S.subtype (g (T p x z)) = T p x z := by
  obtain ⟨g,hg⟩ := (LinearMap.id : S →ₗ[ℚ] S).exists_extend
  exact ⟨g,fun p x z => congrArg S.subtype (LinearMap.congr_fun hg ⟨_,h p x z⟩)⟩

lemma single {L : V →ₗ[ℚ] V} {A : H → Prop} (p : Pal I U F A L l D 0)
    (hA : pr (fun a => ¬ A a) ≤ 1/2) :
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℚ Z) (_ : FiniteDimensional ℚ Z)
      (T : Tab m r H Z) (A' : H → Prop) (f : H → Z →ₗ[ℚ] V),
      finrank ℚ Z ≤ D ∧ B m r l T ∧ eps (1+l) ≤ pr A' ∧
      ∀ a, A' a → E m r l (fun y x z => L (F a y x z) - f a (T y x z)) := by
  have hm : eps 1 ≤ pr A := by rw [pr_not] at hA; norm_num [eps]; linarith
  have hf (a : H) : ∃ (i : I) (f : U →ₗ[ℚ] V), A a →
      E m r l (fun y x z => L (F a y x z) - f (p.T i y x z)) := by
    by_cases ha : A a
    · obtain ⟨i,f,e,he,he'⟩ := p.fit a ha
      refine ⟨i,f,fun _ => ?_⟩
      have hr := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (p.small a))
      convert he using 1
      funext y x z
      have h := he' y x z
      rwa [hr,Submodule.mem_bot,sub_eq_zero] at h
    · exact ⟨Classical.arbitrary I,0,fun h => (ha h).elim⟩
  choose i f h using hf
  obtain ⟨j,hj⟩ := freeze A i p.count hm
  obtain ⟨S,hS,hs⟩ := p.thin j
  obtain ⟨g,hg⟩ := restrictInput S _ hs
  refine ⟨S,inferInstance,inferInstance,inferInstance,_,_,fun a => (f a).comp S.subtype,
    hS,(p.reg j).map g,hj,?_⟩
  rintro a ⟨ha,rfl⟩
  simpa only [LinearMap.comp_apply,hg] using h a ha

end Cyclic.Orders.Drop
end
