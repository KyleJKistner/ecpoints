import MRField.Release.QAProbeBox
import MRField.Release.QACornerCore

/-! Use the actual §6 polynomial at the old vertex, including a
changed lattice and arbitrary characterwise normalized cochains.
No comparison with a separately chosen full-trace cocycle is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7200
namespace QAProbe.Pullback
open QACorner MRChecks.Expansion Finset
open scoped Classical
variable {ι R G H U V T W : Type} [DecidableEq ι] [CommRing R] [Group G] [Group H]
    [AddCommGroup U] [Module R U] {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {s : R →+* ZMod p} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] [AddCommGroup W]
    (φ : H →* G) (F : Facets π z J G U)

def facets : Facets π z J H U where
  out := F.out
  regular := F.regular
  a g := F.a (φ g)
  law g h i := by rw [map_mul]; exact F.law _ _ _
  base g := F.base (φ g)
  raw g := F.raw (φ g)
  missing g := F.missing (φ g)
  proper g h I hi := by rw [map_mul]; exact F.proper _ _ _ hi

variable {F} (X : Levels F s V T)

abbrev levels :
    letI := DistribMulAction.compHom V φ
    letI := DistribMulAction.compHom T φ
    Levels (facets φ F) s V T := by
  letI := DistribMulAction.compHom V φ
  letI := DistribMulAction.compHom T φ
  exact ⟨X.zero,X.red,X.smul,X.hi,X.kills,fun g => X.low (φ g),fun g => X.upper (φ g)⟩

variable (ι₀ : V →+ W) (inj : Function.Injective ι₀) (sur : Function.Surjective X.red)

/-- The old polynomial and its first digit are only reindexed. -/
def side (inj : Function.Injective ι₀) (sur : Function.Surjective X.red) :
    Side H π p z J W :=
  letI := DistribMulAction.compHom V φ
  letI := DistribMulAction.compHom T φ
  letI := (levels φ X).oldAction
  { M := Poly.Coeff J V
    T := T
    box := (levels φ X).box
    coord := ι₀
    inj := inj
    sur := sur }

theorem old (g : H) :
    (side φ X ι₀ inj sur).cochain g = X.oldVector (φ g) := rfl

theorem read (g : H) {I : Finset ι} (hi : I ⊆ J) :
    (side φ X ι₀ inj sur).read ((side φ X ι₀ inj sur).cochain g) I =
      ι₀ (X.red (F.raw (φ g) I)) :=
  (side φ X ι₀ inj sur).read_old g hi

theorem switches (τ : ι → H) (c : ι → ℤ)
    (base : ∀ i u, X.red (F.base (φ (τ i)) u) = X.red u)
    (slope : ∀ i, ∀ j ∈ J, F.digit s (φ (τ i)) j =
      if j = i then (c i : ZMod p) else 0) :
    (side φ X ι₀ inj sur).Switches τ c :=
  ⟨base,slope⟩

theorem continuous [TopologicalSpace G] [TopologicalSpace H] (cont : Continuous φ)
    (lc : F.continuous) : IsLocallyConstant (side φ X ι₀ inj sur).cochain :=
  (X.old_continuous lc).comp_continuous cont

end QAProbe.Pullback
#print axioms QAProbe.Pullback.facets
#print axioms QAProbe.Pullback.levels
#print axioms QAProbe.Pullback.old
#print axioms QAProbe.Pullback.read
#print axioms QAProbe.Pullback.switches
#print axioms QAProbe.Pullback.continuous
