import OrdersBinForm

/-! Right translation by a level n element changes a polynomial
of weight k by a polynomial of weight at most k-n. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical
set_option autoImplicit false
variable {d k l n : ℕ} {G : Model d} {f g : Vec d → ℝ} {z : Vec d}

def Drop (G : Model d) (n k : ℕ) (f : Vec d → ℝ) :=
  Form G (k-n) f ∧ (k < n → ∀ x, f x = 0)

namespace Drop

lemma mono (h : Drop G n k f) (hl : k ≤ l) : Drop G n l f :=
  ⟨h.1.mono (Nat.sub_le_sub_right hl _), fun hh => h.2 (hl.trans_lt hh)⟩

lemma plus (hf : Drop G n k f) (hg : Drop G n k g) :
    Drop G n k (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,fun h x => by simp [hf.2 h x,hg.2 h x]⟩

lemma times (hf : Drop G n k f) (hg : Form G l g) :
    Drop G n (k+l) (fun x => f x * g x) := by
  by_cases h : k < n
  · simp only [hf.2 h,zero_mul]
    exact ⟨.const _,fun _ _ => rfl⟩
  exact ⟨(hf.1.mul hg).mono (by omega),fun h' => by omega⟩

lemma scalar (a : ℝ) (hf : Drop G n k f) : Drop G n k (fun x => a*f x) :=
  ⟨hf.1.scale _,fun h x => by simp [hf.2 h x]⟩

theorem cross {F : Vec d → Vec d → ℝ} (hz : G.level n z) (hF : Cross G.w k F) :
    Drop G n k (fun x => F x z) := by
  induction hF with
  | zero => exact ⟨.const _,fun _ _ => rfl⟩
  | pair i j =>
    have hj : Drop G n (G.w j) (fun _ => z j) := ⟨.const _,fun h _ => hz j h⟩
    simpa only [add_comm,mul_comm] using hj.times (Form.variable_at G i)
  | left i _ ih =>
    simpa only [add_comm,mul_comm] using ih.times (Form.variable_at G i)
  | right i _ ih => exact (ih.scalar (z i)).mono (Nat.le_add_left _ _)
  | scale a _ ih => exact ih.scalar a
  | add _ _ ih ig => exact ih.plus ig
  | mono h _ ih => exact ih.mono h

lemma coordinate (hz : G.level n z) (i : Fin d) :
    Drop G n (G.w i) (fun x => G.mul x z i - x i) := by
  have h : Drop G n (G.w i) (fun _ => z i) := ⟨.const _,fun he _ => hz i he⟩
  convert (cross hz (G.law i)).plus h using 1
  funext x
  ring

lemma translated (hf : Form G k f) (z : Vec d) : Form G k (fun x => f (G.mul x z)) := by
  induction hf with
  | const => exact .const _
  | add _ _ ih ig => exact ih.add ig
  | var i _ ih =>
    have hx : Form G (G.w i) (fun x => G.mul x z i) := by
      simpa only [Nat.sub_zero,sub_add_cancel] using
        (coordinate (G.level_mono (Nat.zero_le 1) (G.level_one z)) i).1.add (Form.variable_at G i)
    exact hx.mul ih
  | mono h _ ih => exact ih.mono h

theorem change (hf : Form G k f) (hz : G.level n z) :
    Drop G n k (fun x => f (G.mul x z) - f x) := by
  induction hf with
  | const r => simp only [sub_self];exact ⟨.const _,fun _ _ => rfl⟩
  | add _ _ ih ig =>
    convert ih.plus ig using 1
    funext x
    ring
  | @var k f i hf ih =>
    have h₁ := (coordinate hz i).times (translated hf z)
    have h₂ := ih.times (Form.variable_at G i)
    rw [Nat.add_comm k] at h₂
    convert h₁.plus h₂ using 1
    funext x
    ring
  | mono h _ ih => exact ih.mono h

end Drop
#print axioms Drop.change
end Cyclic.Orders.Nil.Bin
end
