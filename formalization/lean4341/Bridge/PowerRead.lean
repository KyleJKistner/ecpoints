import Bridge.PowerDivision
import Bridge.PowerDigits

/-!
# Reading the two columns

The first row of the pairing reads coordinate zero of the second
argument. The two ordinary columns acquire exactly the same integer
coefficients after every integral scalar operation. This is enough
to prove the skew column identity at every precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
namespace ECPoints.Global.PrimitivePair
open ECPoints.RelativeTwist ECPoints.PrimePowerSwitch
open ECPoints.PadicChart Function
open scoped Fin.CommRing Classical

variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
  {A : Type} [AddCommGroup A]
local notation "M" => Tuples (kernel h) A
local notation "T" => translate (A := A) (kernel h) 1
local notation "R" => translate (A := A) (kernel h) 1 ^ q

open ECPoints.PadicChart.TupleLevel (tor killed)
variable (m : ℕ)
local notation "n" => p^(m+1)
local notation "Aₙ" => tor A (p^(m+1))
local notation "V" => Tuples (kernel h) (tor A (p^(m+1)))

open Selmer KummerPreimage Selmer.SwitchRing.Frame
variable {J k : Type} [CommRing J] [StarRing J] [Field k] (C : Cyclo.Data J k N)


lemma H_entry (i : Fin N) (x : A) :
    (H h m (col h x)).val i = (H h m (col h (1 : ℤ))).val i • x := by
  let f : ℤ →+ A := AddMonoidHom.mk' (fun z => z • x) (fun z w => add_smul z w x)
  let t := toTuple (kernel h) f
  have comm (y : Tuples (kernel h) ℤ) : t (translate (kernel h) 1 y) =
      (T) (t y) := rfl
  have eq : t (col h 1) = col h x := by
    apply Subtype.ext
    funext j
    change f ((col h (1 : ℤ)).val j) = _
    rw [col_val,col_val,map_sub]
    have unit : f 1 = x := one_zsmul x
    simp [spike,apply_ite f,unit]
  have hz := map_H h t comm m (col h 1)
  rw [eq] at hz
  exact congrFun (congrArg Subtype.val hz.symm) i

structure Columns (h : N = q*p) (A : Type) [AddCommGroup A] (m : ℕ)
    (C : Cyclo.Data J k N) where
  digits : Digits C.π
  div : ∀ y : Tuples (kernel h) A, ∃ z, p • z = y
  τ : (Two → J) →+ Tuples (kernel h) (tor A (p^(m+1)))
  vanish : ∀ x, τ (C.π ^ m • x) = 0
  root : ∀ x, τ (C.u • x) = translate (kernel h) 1 (τ x)
  killed : ∀ x, (pi h ^ m) (up h m (τ x)) = 0
  X : Two → tor A (p^(m+1))
  column : ∀ i, H h m (col h (X i)) = τ (Pi.single i 1)

namespace Columns
variable {h m C} (Y : Columns h A m C)
local notation "e₀" => (Pi.single (0 : Two) (1 : J))
local notation "e₁" => (Pi.single (1 : Two) (1 : J))
local notation "S" => C.R m


theorem common (s : J) (j : Fin N) :
    ∃ d : ℤ, ∀ i : Two, (Y.τ (s • Pi.single i 1)).val j = d • Y.X i := by
  refine scalar_induction C Y.digits m
    (fun r => ∀ b : Fin N, ∃ d : ℤ,
      ∀ i : Two, (Y.τ (r • Pi.single i 1)).val b = d • Y.X i) ?_ ?_ ?_ ?_ s j
  · intro b
    refine ⟨(H h m (col h (1 : ℤ))).val b, fun i => ?_⟩
    rw [one_smul,← Y.column]
    exact H_entry h m b (Y.X i)
  · intro r t hr ht b
    obtain ⟨u,hu⟩ := hr b
    obtain ⟨v,hv⟩ := ht b
    refine ⟨u-v, fun i => ?_⟩
    rw [sub_smul,map_sub,sub_smul,← hu i,← hv i]
    rfl
  · intro r hr b
    obtain ⟨u,hu⟩ := hr (b+1)
    refine ⟨u,fun i => ?_⟩
    rw [mul_smul,Y.root]
    exact hu i
  · intro r b
    refine ⟨0,fun i => ?_⟩
    rw [mul_smul,Y.vanish,zero_smul]
    rfl


variable {Z : Type*} [AddCommGroup Z] (e : tor A (p^(m+1)) →+ tor A (p^(m+1)) →+ Z)
    (self : ∀ x, e x x = 0) (anti : ∀ x y, e x y = - e y x)

include self in
lemma diag (s : J) (i : Two) : e (Y.X i) ((Y.τ (s • Pi.single i 1)).val 0) = 0 := by
  obtain ⟨d,hd⟩ := Y.common s 0
  rw [hd,map_zsmul,self,smul_zero]

include anti in
lemma swap (s : J) (i j : Two) :
    e (Y.X i) ((Y.τ (s • Pi.single j 1)).val 0) =
      - e (Y.X j) ((Y.τ (s • Pi.single i 1)).val 0) := by
  obtain ⟨d,hd⟩ := Y.common s 0
  rw [hd,hd,map_zsmul,map_zsmul,anti,smul_neg]

def read : J →+ Z := AddMonoidHom.mk'
  (fun s => e (Y.X 0) ((Y.τ (star s • (e₁))).val 0)) (by
    intro s t
    rw [star_add,add_smul,map_add]
    exact map_add (e (Y.X 0)) _ _)

lemma read_kill (s : J) (hs : C.π^m ∣ s) : Y.read e s = 0 := by
  have hd : C.π^m ∣ star s := (C.ker m _).mp (by rw [C.starf,(C.ker m _).mpr hs,star_zero])
  obtain ⟨t,ht⟩ := hd
  change e (Y.X 0) ((Y.τ (star s • (e₁))).val 0) = _
  rw [ht,mul_smul,Y.vanish]
  exact map_zero _

def char : (S) →+ Z := factor C m (Y.read e) (Y.read_kill e)

lemma char_apply (s : J) :
    Y.char e (C.fJ m s) = e (Y.X 0) ((Y.τ (star s • (e₁))).val 0) :=
  factor_apply C m (Y.read e) (Y.read_kill e) s

include self anti in
lemma col_read (i : Two) (y : Two → J) :
    e (Y.X i) ((Y.τ y).val 0) = Y.char e (C.fJ m ((form J).pair (Pi.single i 1) y)) := by
  have split : e (Y.X i) ((Y.τ y).val 0) =
      e (Y.X i) ((Y.τ (y 0 • (e₀))).val 0) + e (Y.X i) ((Y.τ (y 1 • (e₁))).val 0) := by
    have decomp : y = y 0 • (e₀) + y 1 • (e₁) := by
      funext j
      fin_cases j <;> simp
    rw [← map_add]
    exact congrArg (fun x => e (Y.X i) (x.val 0)) ((congrArg Y.τ decomp).trans (map_add _ _ _))
  rw [split]
  fin_cases i
  · simp [form,Y.char_apply e,Y.diag e self]
  · simp [form,Y.char_apply e,Y.diag e self]
    exact Y.swap e anti _ _ _

end Columns
end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.Columns.col_read
