import OrdersLayersExactFourDefs

/-! The integral of the quadratic in the path parameter has already
been evaluated in Cubic.eval. The Taylor identity is exact, including
the linear-in-state and constant remainders of the translation. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {T : Form V}

def first (T : Form V) (l : V) (x : V × V) :=
  T l x.1 x.1 / 2 - skew T l x.2 x.1 / 2 + skew T l x.2 x.2 / 6

def second (T : Form V) (l : V) (x : V × V) :=
  T l l x.1 / 2 - skew T l x.2 l / 6

def correction (T : Form V) (l : V) (a b : V × V) :=
  skew T l a.2 b.1 / 2 - skew T l a.2 b.2 / 6

theorem taylor (symm : ∀ u v w, T u v w = T u w v) (l : V) (x : V × V) :
    change T l x = first T l x + second T l x + T l l l / 6 := by
  simp only [change,phase,eval,first,second,skew,Prod.fst_add,Prod.snd_add,
    map_add,LinearMap.add_apply]
  rw [symm x.2 x.1 l,symm l x.1 l,symm x.2 x.2 l,symm l x.2 l]
  ring

lemma first_difference (symm : ∀ u v w, T u v w = T u w v) (l : V) (x a b : V × V) :
    first T l (x+a+b) - first T l (x+a) - first T l (x+b) + first T l x =
      T l a.1 b.1 - (correction T l a b + correction T l b a) := by
  simp only [first,correction,skew,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
  rw [symm l b.1 a.1]
  ring

lemma second_difference (T : Form V) (l : V) (x a b : V × V) :
    second T l (x+a+b) - second T l (x+a) - second T l (x+b) + second T l x = 0 := by
  simp only [second,skew,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
  ring

theorem increment_eq (symm : ∀ u v w, T u v w = T u w v) (l : V) (x a b : V × V) :
    increment T l x a b =
      T l a.1 b.1 - (correction T l a b + correction T l b a) := by
  simp only [increment,taylor symm]
  linarith only [first_difference symm l x a b,second_difference T l x a b]

#print axioms taylor
#print axioms increment_eq
end Cyclic.Orders.NearFour.Exact.Cubic
end
