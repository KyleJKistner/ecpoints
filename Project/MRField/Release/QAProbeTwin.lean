import MRField.Release.QAProbeLaw
import MRChecks.Layout
import MRChecks.Primitive

/-! Assembling a Fresh.Sheet with the scalar top coefficient of the old
cup. The primitive equation is precisely the one for that coefficient.
No equation on a new corner is used to define the sheet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace QAProbe
open MRChecks MRChecks.Inertia MRChecks.Cochains MRChecks.Expansion
open MRChecks.Layout MRChecks.Directions MRChecks.Fresh Finset
open scoped Classical

variable {G R ι : Type} [Group G] [CommRing R] [DecidableEq ι] {p l : ℕ}
    {π : R} {z : ι} {J : Finset ι} {V : Type} [AddCommGroup V]

/-- A box on one side with its residual coordinates in the chosen plan. -/
structure Side (G : Type) [Group G] (π : R) (p : ℕ) (z : ι) (J : Finset ι)
    (V : Type) [AddCommGroup V] where
  M : Type
  T : Type
  [am : AddCommGroup M]
  [mod : Module (ZMod p) M]
  [gm : DistribMulAction G M]
  [at₀ : AddCommGroup T]
  [gt : DistribMulAction G T]
  box : Expansion.Box π z J G (ZMod p) M T
  coord : box.V →+ V
  inj : Function.Injective coord
  sur : Function.Surjective box.red

attribute [instance] Side.am Side.mod Side.gm Side.at₀ Side.gt

namespace Side
variable (X : Side G π p z J V)

abbrev read := Box.coord X.box X.coord
abbrev cochain := Expansion.old X.box

theorem read_old (g : G) {H : Finset ι} (hH : H ⊆ J) :
    X.read (X.cochain g) H = X.coord (X.box.red (X.box.raw g H)) :=
  Box.coord_old _ _ _ hH

theorem unique (x y : X.M) (h : ∀ H ⊆ J, X.read x H = X.read y H) : x = y :=
  Box.coord_unique _ _ X.inj _ _ h

theorem vanish {g : G} (hz : ∀ H ⊆ J, X.read (X.cochain g) H = 0) : X.cochain g = 0 := by
  apply X.unique
  intro H hH
  rw [hz H hH]
  simp [read,Box.coord,hH]

/-- Coordinate information on the underlying fixed action and on the
scalar switches, before forming the polynomial action. -/
structure Switches (τ : ι → G) (c : ι → ℤ) : Prop where
  base : ∀ i u, X.box.red (X.box.base (τ i) u) = X.box.red u
  first : ∀ i, ∀ k ∈ J, X.box.scalar (X.box.a (τ i) k) =
    if k = i then (c i : ZMod p) else 0

theorem law {τ : ι → G} {c : ι → ℤ} (h : X.Switches τ c) (out : ∀ i ∉ J, c i = 0) :
    Law τ X.cochain c X.read := Box.law _ X.sur _ _ _ h.base h.first out

end Side

def endsAt (L : List ι) (i : ι) : Prop := ∃ t, L = t ++ [i]

theorem start_of_end {M : Type} [AddCommGroup M] (τ : ι → G) (x : G → M)
    (L : List ι) (h : ∀ i, endsAt L i → x (τ i) = 0) : start τ x L := by
  induction L with
  | nil => trivial
  | cons j L ih =>
    rw [start]
    constructor
    · rintro rfl
      exact h j ⟨[],rfl⟩
    apply ih
    rintro i ⟨t,rfl⟩
    exact h i ⟨j::t,rfl⟩

variable [Fact p.Prime] {Λ : Type} {W : Plan p l Λ} {j : Fin l}

/-- The product field is instantiated by the §6 squarefree convolution
on J. The formula is stated on the untruncated box coordinates, so the
product formula there is definitionally the required one. -/
structure Twin (G : Type) [Group G] (π : R) (j : Fin l) (W : Plan p l Λ) where
  X : Side G π p j W.J W.V
  Y : Side G π p j W.J W.W
  B : X.M →+ Y.M →+ ZMod p
  product : ∀ x y, B x y = ∑ H ∈ W.J.powerset,
      β W (X.coord (X.box.read H x)) (Y.coord (Y.box.read (W.J \ H) y))

namespace Twin
variable (T : Twin G π j W)

def pair (g : G) (H : Finset (Fin l)) : Value W :=
  (T.X.read (T.X.cochain g) H,T.Y.read (T.Y.cochain g) H)

def oldCup := cup T.B T.X.cochain T.Y.cochain

theorem product_eq (x : T.X.M) (y : T.Y.M) :
    T.B x y = Local.top (β W) W.J (T.X.read x) (T.Y.read y) := by
  rw [T.product,Local.top]
  refine sum_congr rfl fun H hh => ?_
  simp only [Side.read,Box.coord,ite_eq_left (mem_powerset.mp hh),ite_eq_left sdiff_subset]

variable [DistribMulAction G (ZMod p)] (b : G → ZMod p)
    (hb : ∀ g h, d1 b g h = T.oldCup g h)

def sheet (hb : ∀ g h, d1 b g h = T.oldCup g h) : Sheet G W.J (β W) where
  M := T.X.M
  N := T.Y.M
  A := ZMod p
  x := T.X.cochain
  y := T.Y.cochain
  b := b
  B := T.B
  X := T.X.read
  Y := T.Y.read
  proj := AddMonoidHom.id _
  offset := 0
  hb := hb
  prod := T.product_eq

variable (τ : Cell W.s.pads Bool → Fin l → G) (a : Cell W.s.pads Bool)
    (c : Cell W.s.cells Bool)

theorem match_zero (u : Cell W.s.pads Bool) (i : Fin l) (hi : i ∉ W.J) :
    W.s.matchAt u a i = 0 := by
  have no : i ∉ W.s.pads := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hi (W.s.il h)
    exact hi (W.s.ir h)
  simp [Split.matchAt,no]

/-- All fields of Fresh.Old. In particular the two normality fields
need only the final index of each string. -/
theorem old (vec : G → Layout.Vector W)
    (matchPair : ∀ g I, I ⊆ W.s.cells → T.pair g I = vec g (cut c I))
    (lx : ∀ u, T.X.Switches (τ u) (W.s.matchAt u a))
    (ly : ∀ u, T.Y.Switches (τ u) (-W.s.matchAt u a))
    (ends : ∀ u i, endsAt W.s.l i ∨ endsAt W.s.r i →
      ∀ H ⊆ W.J, T.pair (τ u i) H = 0) :
    Old W.s vec τ a c (T.sheet b hb) := by
  have vanish (u i) (hi : endsAt W.s.l i ∨ endsAt W.s.r i) :
      T.X.cochain (τ u i) = 0 ∧ T.Y.cochain (τ u i) = 0 :=
    ⟨T.X.vanish fun H hH => congrArg Prod.fst (ends u i hi H hH),
     T.Y.vanish fun H hH => congrArg Prod.snd (ends u i hi H hH)⟩
  refine ⟨matchPair,fun u => T.X.law (lx u) (match_zero a u),?_,
    fun u => scalar_fixes (τ u),?_,?_⟩
  · intro u
    apply T.Y.law (ly u)
    intro i hi
    rw [Pi.neg_apply,match_zero a u i hi,neg_zero]
  · exact fun u => ⟨start_of_end _ _ _ (fun i hi => (vanish u i (.inl hi)).1),
      start_of_end _ _ _ (fun i hi => (vanish u i (.inr hi)).1)⟩
  exact fun u => ⟨start_of_end _ _ _ (fun i hi => (vanish u i (.inl hi)).2),
    start_of_end _ _ _ (fun i hi => (vanish u i (.inr hi)).2)⟩

end Twin
end QAProbe
#print axioms QAProbe.Side.read_old
#print axioms QAProbe.Side.unique
#print axioms QAProbe.Side.law
#print axioms QAProbe.start_of_end
#print axioms QAProbe.Twin.product_eq
#print axioms QAProbe.Twin.sheet
#print axioms QAProbe.Twin.old
