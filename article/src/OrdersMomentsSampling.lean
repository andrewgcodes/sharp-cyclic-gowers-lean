import OrdersMomentsBase

noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

section
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

lemma combine {P Q R : X → Prop} {a b : ℝ} (hp : pr P ≤ a) (hq : pr Q ≤ b)
    (hr : ∀ x, ¬P x → ¬Q x → ¬R x) : pr R ≤ a + b := by
  refine (pr_mono ?_).trans ((union_bound P Q).trans (add_le_add hp hq))
  intro x hx
  by_contra! h
  exact hr x h.1 h.2 hx

lemma choose_slice (P : X → Y → Prop) :
    ∃ x, pr (P x) ≤ pr (fun z : X × Y => P z.1 z.2) := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun x => pr (P x)) univ_nonempty
  rw [pr_pair P]
  exact ⟨x, Law.le_avg _ fun z _ => hx z (mem_univ z)⟩

lemma choose_slice' (P : X → Y → Prop) :
    ∃ y, pr (fun x => P x y) ≤ pr (fun z : X × Y => P z.1 z.2) := by
  obtain ⟨y,_,hy⟩ := exists_min_image univ (fun y => pr (fun x => P x y)) univ_nonempty
  rw [pr_pair_rev P]
  exact ⟨y, Law.le_avg _ fun z _ => hy z (mem_univ z)⟩

lemma exists_not {P : X → Prop} (hp : pr P < 1) : ∃ x, ¬P x :=
  pr_exists (by rw [pr_not]; linarith)

lemma union3 {P Q R : X → Prop} {a b c : ℝ} (hp : pr P ≤ a) (hq : pr Q ≤ b) (hr : pr R ≤ c)
    (habc : a + b + c < 1) : ∃ x, ¬P x ∧ ¬Q x ∧ ¬R x := by
  have h := (union_bound (fun x => P x ∨ Q x) R).trans
    (add_le_add ((union_bound P Q).trans (add_le_add hp hq)) hr)
  obtain ⟨x,hx⟩ := exists_not (h.trans_lt habc)
  exact ⟨x,fun u => hx (.inl (.inl u)),fun u => hx (.inl (.inr u)),fun u => hx (.inr u)⟩

lemma pr_iso (e : X ≃ Y) (P : Y → Prop) : pr (fun x => P (e x)) = pr P := by
  rw [Gowers.pr_expect,Gowers.pr_expect]
  exact Fintype.expect_equiv e _ _ fun _ => rfl

lemma pr_second (P : Y → Prop) (X : Type) [Fintype X] [Nonempty X] :
    pr (fun z : X × Y => P z.2) = pr P := by
  rw [pr_pair (fun (_ : X) y => P y), Law.avg_const]

end

section
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]

lemma pr_affine (f : X → Y) (hf : ∀ x y, f (x+y) = f x + f y)
    (hs : Function.Surjective f) (P : Y → Prop) (a : Y) :
    pr (fun x => P (a + f x)) = pr P := by
  have shift (y : Y) : pr (fun x => P (a + f x + y)) = pr (fun x => P (a + f x)) := by
    obtain ⟨b,rfl⟩ := hs y
    simpa only [hf,add_assoc] using (pr_shift (fun x => P (a + f x)) b)
  have h := (pr_pair (fun x y => P (a + f x + y))).symm.trans
    (pr_pair_rev (fun x y => P (a + f x + y)))
  simp only [shift,pr_add,Law.avg_const] at h
  exact h.symm

lemma pr_hom (f : X → Y) (hf : ∀ x y, f (x+y) = f x + f y)
    (hs : Function.Surjective f) (P : Y → Prop) : pr (fun x => P (f x)) = pr P := by
  simpa only [zero_add] using pr_affine f hf hs P 0

end

variable {k : ℕ} {H : Type} [AddCommGroup H]

lemma update_add (h t : Steps k H) (i : Fin k) (a b : H) :
    Function.update (h+t) i (a+b) = Function.update h i a + Function.update t i b := by
  ext j
  by_cases e : j = i <;> simp [e]

lemma step_update (h : Steps k H) (i : Fin k) (b : H) :
    Function.update h i b = h + pin i (b - h i) := by
  ext j
  by_cases e : j = i
  · subst j
    simp [pin_self]
  · simp [e,pin_ne e]

lemma grow_add (i : Fin k) (c d : Params k H) (a b : H) :
    grow i (c+d) (a+b) = grow i c a + grow i d b :=
  Prod.ext (by simp only [grow,Prod.fst_add,pin_add]; abel) rfl

lemma tail_add (i : Fin k) (c d : Params k H) (a b : H) :
    tail i (c+d) (a+b) = tail i c a + tail i d b :=
  Prod.ext (update_add _ _ _ _ _) (by simp only [tail,Prod.fst_add,Prod.snd_add,Pi.add_apply]; abel)

lemma slot_add (u : Word k) (c d : Params k H) :
    slot u (c+d) = slot u c + slot u d := by
  simp only [slot_eq,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib]
  abel

lemma mask_add (u : Word k) (h t : Steps k H) : mask u (h+t) = mask u h + mask u t := by
  ext j
  by_cases e : j ∈ u <;> simp [mask,e]

lemma move_add (u : Word k) (c d : Params k H) (h t : Steps k H) :
    move u (c+d) (h+t) = move u c h + move u d t :=
  Prod.ext (by simp only [move,Prod.fst_add,mask_add]; abel) (slot_add _ _ _)

variable [Fintype H]

lemma pr_grow (i : Fin k) (P : Params k H → Prop) :
    pr (fun z : Params k H × H => P (grow i z.1 z.2)) = pr P := by
  apply pr_hom (fun z : Params k H × H => grow i z.1 z.2) (fun _ _ => grow_add _ _ _ _ _)
  intro c
  exact ⟨(c,0),by simp [grow,show pin i (0 : H) = 0 by ext j; simp [pin]]⟩

lemma pr_tail (i : Fin k) (P : Params k H → Prop) :
    pr (fun z : Params k H × H => P (tail i z.1 z.2)) = pr P := by
  apply pr_hom (fun z : Params k H × H => tail i z.1 z.2) (fun _ _ => tail_add _ _ _ _ _)
  intro c
  exact ⟨((c.1,c.2-c.1 i),c.1 i),by simp [tail]⟩

lemma pr_move (u : Word k) (P : Params k H → Prop) :
    pr (fun z : Params k H × Steps k H => P (move u z.1 z.2)) = pr P := by
  apply pr_hom (fun z : Params k H × Steps k H => move u z.1 z.2)
    (fun _ _ => move_add _ _ _ _ _)
  intro c
  exact ⟨((0,c.2),c.1),by simp [move,slot_eq,show mask u (0 : Steps k H) = 0 by
    ext j; simp [mask]]⟩

lemma pr_slot (u : Word k) (P : H → Prop) :
    pr (fun c : Params k H => P (slot u c)) = pr P := by
  apply pr_hom (slot u) (slot_add u)
  intro x
  exact ⟨(0,x),by simp [slot_eq]⟩

end Cyclic.Orders.Moments
end
