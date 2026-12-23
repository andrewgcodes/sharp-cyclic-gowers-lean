import OrdersFixedWordsPayment

/-! Count the private rows and defect equations in
each unary request. Counts are independent of the index group,
the generators and the length of the formal words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tests
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr pr_mono)
open Ordered (Idx)
open NearFour (Vec)
open NearFour.Three (Pass Family box_add box_sub box_neg)
open Drop (Trio total move)
open Replicas (three)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [AddCommGroup I] [Fintype I]
    {l n k d r e A m j s C b : ℕ} {W : Vec d} {U : Vec r}

section
variable {X : Type} {P Q : (X → Prop) → Prop}

def Handles (n : ℕ) (P : (X → Prop) → Prop) :=
  ∃ s : Finset X, s.card ≤ n ∧ ∀ h : X → Prop, (∀ x ∈ s, h x) → P h

lemma unit (x : X) : Handles 1 (fun h => h x) :=
  ⟨{x},by simp,fun h hh => hh x (mem_singleton_self _)⟩

lemma Handles.both (hp : Handles n P) (hq : Handles m Q) :
    Handles (n+m) (fun h => P h ∧ Q h) := by
  obtain ⟨s,hs,hu⟩ := hp
  obtain ⟨t,ht,hv⟩ := hq
  exact ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),fun h hh =>
    ⟨hu h (fun x hx => hh x (mem_union_left _ hx)),
      hv h (fun x hx => hh x (mem_union_right _ hx))⟩⟩

lemma all {P : Fin j → (X → Prop) → Prop} (hp : ∀ i, Handles n (P i)) :
    Handles (j*n) (fun h => ∀ i, P i h) := by
  choose s hs hu using hp
  refine ⟨univ.biUnion s,?_,fun h hh i => hu i h
    (fun x hx => hh x (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))⟩
  exact card_biUnion_le.trans ((sum_le_sum (fun i _ => hs i)).trans_eq (by simp))

#print axioms Handles.both
#print axioms all
end

/-! A bound for the complete finite collection of unary requirements. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

def initialCost (j : ℕ) := j*(1+1)
def refCost (j : ℕ) := initialCost j + (initialCost j + 1)
def sharedCost (j : ℕ) := refCost j + (refCost j + (refCost j + ((1+1)+(1+1))))
def asks (j : ℕ) := j*(1+(1+sharedCost j))

lemma initial_count (x : I) : Handles (initialCost j) (initial D x) := by
  unfold initial initialCost
  apply all
  intro i
  exact (unit _).both (unit _)

lemma ref_count (x t : I) : Handles (refCost j) (reference D x t) :=
  (initial_count D x).both ((initial_count D (x+t)).both (unit (edge x t)))

omit [Fintype I] in
lemma accepted_count (z : Trio I) : Handles (1+1) (accepted z) :=
  (unit (edge z.1 z.2.1)).both (unit (edge (z.1+z.2.1) z.2.2))

lemma shared_count (z : Trio I) (v : I × I) : Handles (sharedCost j) (shared D z v) :=
  (ref_count D z.1 v.1).both ((ref_count D z.2.1 v.2).both
    ((ref_count D z.2.2 (-(v.1+v.2))).both ((accepted_count z).both (accepted_count (move z v)))))

theorem count (z : Trio I) (w : Fin j → I × I) (a : I) (f : I × I → I) :
    Handles (asks j) (request D z w a f) := by
  unfold request asks
  apply all
  intro i
  exact (unit (edge a (f (w i)))).both ((unit (single (a+f (w i)))).both (shared_count D z (w i)))

#print axioms count
end

/-! The only private lists requested belong to the prescribed subset. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

def legal (S : I → Prop) : Ask I → Prop
  | .inl a => S a
  | .inr _ => True

lemma init_guard {x : I} (hx : D.T x) {h : Ask I → Prop}
    (ht : initial D x (fun i => legal S i → h i)) : initial D x h :=
  fun i => ⟨(ht i).1 trivial,(ht i).2 (D.live x hx i)⟩

lemma ref_guard {x t : I} (hx : D.T x) (hy : D.T (x+t)) {h : Ask I → Prop}
    (ht : reference D x t (fun i => legal S i → h i)) : reference D x t h :=
  ⟨init_guard D hx ht.1,init_guard D hy ht.2.1,ht.2.2 trivial⟩

variable {D} (T : Second D A C)

lemma shared_guard {h : Ask I → Prop} (i : Fin j)
    (ht : shared D T.z (T.w i) (fun t => legal S t → h t)) : shared D T.z (T.w i) h := by
  obtain ⟨ha,hb,hc⟩ := T.ref.1
  obtain ⟨hd,he,hf⟩ := (T.other_ref i).1
  obtain ⟨h₁,h₂,h₃,⟨h₄,h₅⟩,h₆,h₇⟩ := ht
  exact ⟨ref_guard D ha hd h₁,ref_guard D hb he h₂,ref_guard D hc hf h₃,
    ⟨h₄ trivial,h₅ trivial⟩,h₆ trivial,h₇ trivial⟩

theorem guard {h : Ask I → Prop} (a : I) (f : I × I → I)
    (hf : ∀ i, D.T (a+f (T.w i)))
    (ht : request D T.z T.w a f (fun i => legal S i → h i)) :
    request D T.z T.w a f h :=
  fun i => ⟨(ht i).1 trivial,(ht i).2.1 (D.valid _ (hf i)),shared_guard T i (ht i).2.2⟩

#print axioms guard
end

/-! Record the finite request of each label before
choosing a live observation. The only calls to private bounds
needed here are on the known domain. -/
section
variable {key : I → I → Idx n} {P : I → Vec r} {S : I → Prop} (D : First j k m s W P key S)

variable {D} (T : Second D A C)

def needs (a : I) (f : I × I → I) : Finset (Ask I) :=
  (count D T.z T.w a f).choose.filter (legal S)

lemma bounded (a : I) (f : I × I → I) : (needs T a f).card ≤ asks j :=
  (card_filter_le _ _).trans (count D T.z T.w a f).choose_spec.1

lemma use_needs (a : I) (f : I × I → I) {h : Ask I → Prop}
    (hf : ∀ i, D.T (a+f (T.w i))) (hv : ∀ i ∈ needs T a f, h i) :
    request D T.z T.w a f h :=
  guard T a f hf ((count D T.z T.w a f).choose_spec.2 _
    (fun i hi he => hv i (mem_filter.mpr ⟨hi,he⟩)))

def Good (key : I → I → Idx n) (P : I → Vec r) (W : Vec d)
    (l : ℕ) (v : Value I n) (s : Finset (Ask I)) :=
  ∀ i ∈ s, TrueAt key P W l v i

theorem conclude {x : Trio I} (hx : T.E x) {u v w : Value I n}
    (hk : l+4 ≤ k) (hm : m ≤ l) (ha : l+5 ≤ A)
    (hu : Good key P W l u (needs T x.1 Prod.fst))
    (hv : Good key P W l v (needs T x.2.1 Prod.snd))
    (hw : Good key P W l w (needs T x.2.2 (fun h => -(h.1+h.2))))
    (ev : Match D (l+1) (v-u)) (ew : Match D (l+1) (w-u)) :
    IBox m (T.U (total x)) (pay x u v w) :=
  payment T hx hk hm ha
    (use_needs T _ _ (fun i => (T.copies x hx i).1.1) hu)
    (use_needs T _ _ (fun i => (T.copies x hx i).1.2.1) hv)
    (use_needs T _ _ (fun i => (T.copies x hx i).1.2.2) hw) ev ew

#print axioms conclude
end

end Cyclic.Orders.Joint.Tests
end
