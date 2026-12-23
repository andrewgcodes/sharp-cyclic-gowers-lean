import OrdersTripletBoard

/-! The first labels collide with a common prefix.
Both horizontal labels are then tested on each signed word. The
same progression works after adding words at different prefixes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}

section
def star (a z : ZMod p) (g : Grid p) := point g a - point g z

def observe (z : ZMod p) (x : Fin u → ZMod p) (w : Fin u → Formal (ZMod p))
    (g : Grid p) := ∑ i, (w i).eval (star (x i) z g)

variable {g : Grid p}

theorem Patch.word (Q : Patch j e U g) {w : Formal (ZMod p)}
    (h : Q.leading a = Q.leading z)
    (ha : w.Valid (Q.tag a)) (hz : w.Valid (Q.tag z)) (hw : w.length ≤ 2^l) :
    IBox (l+1+(e+1)) U (w.eval (star a z g)) := by
  let T := fun a => Q.last a ∘ Q.tag a
  have h₀ (t : ZMod p) (ht : w.Valid (Q.tag t)) : w.eval (T t) = 0 :=
    ht.eval_eq_zero _ (fun _ _ he => congrArg (Q.last t) he)
  have he (x) : IBox (e+1) U ((star a z g - (T a - T z)) x) := by
    have h₁ := (Q.close a x).sub (Q.close z x)
    rw [h] at h₁
    convert h₁ using 1
    simp only [star,T,Pi.sub_apply,Function.comp_apply]
    abel
  have hc : cost (Stack.net w) ≤ 2^(l+1) :=
    (Stack.net_mass w).trans ((Nat.mul_le_mul_right 2 hw).trans_eq (pow_succ _ _).symm)
  have h₁ := Wide.grouped he hc
  rwa [Stack.net_eval,Formal.eval_sub_fun,Formal.eval_sub_fun,h₀ a ha,h₀ z hz,sub_self,sub_zero] at h₁

lemma add_entries {c : Fin u → ℝ} (hc : ∀ i, IBox e U (c i)) (hu : u ≤ 2^k) :
    IBox (k+e) U (∑ i, c i) := by
  have hw : cost (fun _ : Fin u => (1:ℤ)) ≤ 2^k := by simpa [cost] using hu
  simpa only [eval,one_smul] using Wide.grouped hc hw

theorem Patch.joint (Q : Patch j e U g) {x : Fin u → ZMod p} {w : Fin u → Formal (ZMod p)}
    (hu : u ≤ 2^k) (h : ∀ i, Q.leading (x i) = Q.leading z)
    (ha : ∀ i, (w i).Valid (Q.tag (x i))) (hz : ∀ i, (w i).Valid (Q.tag z))
    (hw : ∀ i, (w i).length ≤ 2^l) :
    IBox (k+(l+1+(e+1))) U (observe z x w g) :=
  add_entries (fun i => Q.word (h i) (ha i) (hz i) (hw i)) hu

#print axioms Patch.word
#print axioms Patch.joint
end

/-! Allow the scalar tests to use a bounded list of
different prefixes. Only one observation is supplied per role. -/
section
variable (F : Board n e W f)

def sample (z : ZMod p) (x : Fin u → ZMod p) (w : Fin u → Formal (ZMod p)) : Value (ZMod p) n :=
  Sum.elim (fun a => observe z x w (f a)) (fun i => observe z x w (F.P i))

lemma observe_sub (x : Fin u → ZMod p) (w : Fin u → Formal (ZMod p))
    (a b : ZMod p) :
    observe z x w (f a + f b - f (a+b) - F.P (F.key a b)) =
      Tests.delta F.key (sample F z x w) a b := by
  change _ = observe z x w (f a) + observe z x w (f b) -
    observe z x w (f (a+b)) - observe z x w (F.P (F.key a b))
  simp only [observe,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Formal.eval_add_fun,← Formal.eval_sub_fun,← Formal.eval_sub_fun]
  apply congrArg (w i).eval
  funext t
  simp only [star,point,Pi.sub_apply,Pi.add_apply]
  abel

#print axioms observe_sub
end

/-! Use the prefix condition jointly on the entire
list of words. The query itself has no dependence on the
requested stack precision. -/
section
variable (F : Board n e W f) (R : Private s r f)

def leading : Ask (ZMod p) → ZMod p → Idx (s+n)
  | .inl a => Batch.widen (Nat.le_add_right _ _) ∘ (R.hit a).leading
  | .inr (a,b) => Batch.widen (Nat.le_add_left _ _) ∘ (F.debt a b).leading

def labels : Ask (ZMod p) → ZMod p → ZMod p → Idx (s+n)
  | .inl a => fun x => Batch.widen (Nat.le_add_right _ _) ∘ (R.hit a).tag x
  | .inr (a,b) => fun x => Batch.widen (Nat.le_add_left _ _) ∘ (F.debt a b).tag x

def price (s k l : ℕ) := k+(l+1+(s+1))

theorem valid {w : Fin u → Formal (ZMod p)} {x : Fin u → ZMod p} {q : Ask (ZMod p)}
    (he : n+e ≤ s) (hu : u ≤ 2^k) (hw : ∀ i, (w i).length ≤ 2^l)
    (hc : ∀ i, leading F R q (x i) = leading F R q z)
    (h₁ : ∀ i, (w i).Valid (labels F R q (x i)))
    (h₂ : ∀ i, (w i).Valid (labels F R q z)) :
    Tests.TrueAt F.key R.V W (price s k l) (sample F z x w) q := by
  rcases q with a|⟨a,b⟩
  · have hi := Batch.widen_inj (Nat.le_add_right s n)
    have hh := (R.hit a).joint (z:=z) (x:=x) (w:=w) hu (fun i => hi (hc i))
      (fun i => (h₁ i).mono fun _ _ h => hi h)
      (fun i => (h₂ i).mono fun _ _ h => hi h) hw
    exact ⟨_,0,hh,IBox.zero _ _,add_zero _⟩
  have hi := Batch.widen_inj (Nat.le_add_left n s)
  have hh := (F.debt a b).joint (z:=z) (x:=x) (w:=w) hu (fun i => hi (hc i))
    (fun i => (h₁ i).mono fun _ _ h => hi h)
    (fun i => (h₂ i).mono fun _ _ h => hi h) hw
  rw [observe_sub] at hh
  exact hh.mono (show k+(l+1+(n+e+1)) ≤ price s k l by unfold price;omega)

#print axioms valid
end

/-! One pair of partitions implements every unary query in a finite set. -/
section
variable (F : Board n e W f) (R : Private s r f)

theorem group {Q : Finset (Ask (ZMod p))} (hQ : Q.card ≤ b) (he : n+e ≤ s) :
    ∃ (i : ZMod p → Idx ((s+n)*b)) (t : ZMod p → ZMod p → Idx ((s+n)*b)),
    ∀ {z : ZMod p} {u k l : ℕ} (x : Fin u → ZMod p) (w : Fin u → Formal (ZMod p)),
      u ≤ 2^k → (∀ j, (w j).length ≤ 2^l) → (∀ j, i (x j) = i z) →
      (∀ j, (w j).Valid (t (x j))) → (∀ j, (w j).Valid (t z)) →
      Tests.Good F.key R.V W (price s k l) (sample F z x w) Q := by
  obtain ⟨i,hi⟩ := Mixed.together Q hQ (leading F R)
  choose t ht using fun a => Mixed.together Q hQ (fun q => labels F R q a)
  refine ⟨i,t,?_⟩
  intro z u k l x w hu hw h₀ h₁ h₂ q hq
  exact valid F R he hu hw (fun j => hi _ _ (h₀ j) _ hq)
    (fun j => (h₁ j).mono fun _ _ h => ht _ _ _ h _ hq)
    (fun j => (h₂ j).mono fun _ _ h => ht _ _ _ h _ hq)

#print axioms group
end

end Cyclic.Orders.Joint.Triplet
end
