import OrdersOrderedMass
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Counting Cube
open scoped Pointwise

theorem decode {X : Type} [Fintype X] [Nonempty X] (h : size X ≤ 2^l) :
    ∃ f : Ordered.Idx l → X, Function.Surjective f := by
  have hh : Fintype.card X ≤ Fintype.card (Ordered.Idx l) := by
    rw [Fintype.card_fin]
    unfold size at h
    exact_mod_cast h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨_,Function.invFun_surjective f.injective⟩

theorem idx_size' (l : ℕ) : size (Ordered.Idx l) = 2^l := by
  simp [size,Ordered.Idx]

theorem tag_cover [AddCommGroup H] [Fintype H] {S : H → Prop} (hS : eps l ≤ pr S) :
    ∃ v : Ordered.Idx (l+1) → H, ∃ b : H, S b ∧
    ∀ t, ∃ i p q, S p ∧ S q ∧ t + q = v i + p ∧ (S t → p = t ∧ q = b) := by
  obtain ⟨b,hb⟩ := pr_exists ((eps_pos _).trans_le hS)
  let A := univ.filter S
  have ha : A.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hc : (↑(univ+A).card : ℝ) ≤ (2:ℝ)^l * A.card := by
    apply (len_card _).trans
    have hh := (le_pr _ _).mp hS
    rw [eps,one_div,inv_mul_le_iff₀ (by positivity)] at hh
    exact hh
  obtain ⟨U,_,hu,hw⟩ := ruzsa_covering_add ha hc
  let T := insert b U
  have hn : Nonempty ↥T := ⟨⟨b,mem_insert_self _ _⟩⟩
  have ht : size ↥T ≤ 2^(l+1) := by
    rw [size,Fintype.card_coe,pow_succ]
    have hh := len_insert b U
    change (↑T.card : ℝ) ≤ U.card + (1:ℝ) at hh
    linarith only [hu,hh,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := l)]
  obtain ⟨d,hd⟩ := decode ht
  refine ⟨fun i => (d i).val,b,hb,fun t => ?_⟩
  by_cases h : S t
  · obtain ⟨i,hi⟩ := hd ⟨b,mem_insert_self _ _⟩
    exact ⟨i,t,b,h,hb,by simp only [hi];exact add_comm _ _,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨u,hu',z,hz,e⟩ := mem_add.mp (hw (mem_univ t))
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hz
  obtain ⟨i,hi⟩ := hd ⟨u,mem_insert_of_mem hu'⟩
  refine ⟨i,p,q,(mem_filter.mp hp).2,(mem_filter.mp hq).2,?_,fun ht => (h ht).elim⟩
  simp only [hi,← e]
  abel

variable [AddCommGroup V]

structure Bounds (R : ℕ → V → Prop) : Prop where
  zero : ∀ n, R n 0
  mono : ∀ {a b x}, R a x → a ≤ b → R b x
  add : ∀ {a b x y}, R a x → R b y → R (a+b) (x+y)
  sub : ∀ {a b x y}, R a x → R b y → R (a+b) (x-y)

theorem dbounds : Bounds (fun k => D (H := H) (V := V) r k) :=
  ⟨fun _ => D.zero,D.mono,D.add,D.sub⟩
theorem ebounds : Bounds (fun k => E (H := H) (V := V) m r k) :=
  ⟨fun _ => E.zero,E.mono,E.add,E.sub⟩

theorem Bounds.neg {R : ℕ → V → Prop} (b : Bounds R) {x} (hx : R l x) : R l (-x) := by
  simpa only [zero_add,zero_sub] using b.sub (b.zero 0) hx

def Bounds.balls {R : ℕ → V → Prop} (b : Bounds R) (l : ℕ) : Balls V where
  near t x := R (t*l) x
  zero _ := b.zero _
  inv h := b.neg h
  mono h h' := b.mono h' (Nat.mul_le_mul_right _ h)
  triangle h h' := by rw [add_mul]; exact b.add h h'

variable [AddCommGroup H]
theorem abounds : Bounds (fun k => A (H := H) (V := V) r k) :=
  ⟨fun _ => A.zero,A.mono,A.add,A.sub⟩
theorem bbounds : Bounds (fun k => B (H := H) (V := V) m r k) :=
  ⟨fun _ => B.zero,B.mono,B.add,B.sub⟩

variable [Fintype H]
theorem Bounds.atomAt {R : ℕ → V → Prop} (b : Bounds R)
    (hl : 1 ≤ l) (F : H → V) (P : Ordered.Idx l → V)
    (hp : ∀ t u, ∃ i, R l (F t + F u - F (t+u) - P i))
    (c : V) (h : eps l ≤ pr (fun t => R l (F t - c))) :
    ∃ Q : Ordered.Idx (10*l) → V, ∀ t, ∃ i, R (10*l) (F t - Q i) := by
  obtain ⟨v,_,_,hv⟩ := tag_cover h
  have hc : size (Ordered.Idx (l+1) × Ordered.Idx l × Ordered.Idx l) ≤ 2^(10*l) := by
    rw [size_prod,size_prod,idx_size',idx_size',← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨d,hd⟩ := decode hc
  refine ⟨fun i => F (v (d i).1) + P (d i).2.1 - P (d i).2.2,fun t => ?_⟩
  obtain ⟨i,p,q,hs,ht,he,_⟩ := hv t
  obtain ⟨a,ha⟩ := hp t q
  obtain ⟨c,hc⟩ := hp (v i) p
  obtain ⟨j,hj⟩ := hd (i,a,c)
  refine ⟨j,?_⟩
  simp only [hj]
  rw [he] at ha
  apply b.mono (a := (l+l)+(l+l)) _ (by omega)
  convert b.add (b.sub ha hc) (b.sub hs ht) using 1
  abel

theorem Bounds.atom {R : ℕ → V → Prop} (b : Bounds R)
    (hl : 1 ≤ l) (F : H → V) (P : Ordered.Idx l → V)
    (hp : ∀ t u, ∃ i, R l (F t + F u - F (t+u) - P i))
    (h : eps l ≤ pr (fun t => R l (F t))) :
    ∃ Q : Ordered.Idx (10*l) → V, ∀ t, ∃ i, R (10*l) (F t - Q i) :=
  b.atomAt hl F P hp 0 (by simpa only [sub_zero])

theorem B.atom {F : Tab (m+1) r H V} (hl : 1 ≤ l) (hF : B (m+1) r l F)
    (h : eps l ≤ pr (fun t => E m r l (Ordered.slice F t))) :
    E (m+1) r (10*l) F := by
  obtain ⟨_,P,_,hp⟩ := B_succ.mp hF
  exact E_succ.mpr (ebounds.atom hl (Ordered.slice F) P hp h)

theorem A.atom {F : Row (r+1) H V} (hl : 1 ≤ l) (hF : A (r+1) l F)
    (h : eps l ≤ pr (fun t => D r l (Ordered.slice F t))) :
    D (r+1) (10*l) F := by
  obtain ⟨_,P,_,hp⟩ := A_succ.mp hF
  exact D_succ.mpr (dbounds.atom hl (Ordered.slice F) P hp h)

def vanishCost : ℕ → ℕ
  | 0 => 1
  | r+1 => 10*(2*vanishCost r + 2)

theorem A.vanish {F : Row r H V} (hF : A r l F) (hl : 1 ≤ l)
    (h : eps l ≤ pr (fun z => F z = 0)) : D r (vanishCost r*l) F := by
  induction r generalizing l with
  | zero =>
    obtain ⟨z,hz⟩ := pr_exists ((eps_pos _).trans_le h)
    exact D_zero.mpr ((congrArg F (Subsingleton.elim _ z)).trans hz)
  | succ r ih =>
    rw [← pr_cons] at h
    let j := (2*vanishCost r + 2)*l
    have hj : j = vanishCost r * (2*l) + 2*l := by unfold j; ring
    rw [vanishCost,mul_assoc]
    refine A.atom (l := j) (by omega) (hF.mono (by omega)) ?_
    apply (eps_le (by omega : 2*l ≤ j)).trans
    apply (prune_both hl h).trans
    exact pr_mono fun t ht => (ih ((hF.slice t).mono (by omega : l ≤ 2*l))
      (by omega) ht).mono (by omega)
end Cyclic.Orders.Ordered
end
