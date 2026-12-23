import MRField.Release.QAProbeWorkingTransport

/-! Two concrete stable lattices in the same constituent. The
target may represent a larger lattice after the clearing power. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

open MRScout.Lattice MRScout.Scalar
namespace Transport
variable {R : Type} [AddCommGroup R] {P : QADuality.Piece A p t}
    (I Q : QAInterp.Working P) (c₀ : I.space)
    (ξ : level Q.index.operator 1 ≃+ R) (offset scale depth : ℕ)
    (le : ∀ z : I.space, Coeff.pi p t ^ (depth+offset) • z.val ∈ Q.space)
local notation "π" => Coeff.pi p t

abbrev target : QAProbe.Native.Working A p t R :=
  QAProbe.Native.Working.changed P (π^offset • c₀.val) Q.space Q.stable Q.inside ξ scale

def cleared : Transport (target I Q c₀ ξ offset scale) where
  start := I
  shift := c₀
  offset := offset
  depth := depth
  inside z := by
    have h := le z
    rw [pow_add π,mul_smul] at h
    exact ⟨⟨_,h⟩,rfl⟩

def unchanged (ξ : level I.index.operator 1 ≃+ R) : Transport (target I I c₀ ξ 0 0) :=
  cleared I I c₀ ξ 0 0 0 (fun z => by simpa using z.property)

variable (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool) (E : ByOption F)
    {M n : ℕ} (Y : F.Matrix M) (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "G" => matrixGrid F j ht Y
local notation "ψ" => atVertex G u v side (insert j J')
local notation "D" => insert j J'
local notation "B" => cleared I Q c₀ ξ offset scale depth le

theorem target_at :
    (target I Q c₀ ξ offset scale).AtVertex F j ht side Y u v J'
      (Q.action ψ (signed_lc _ _ _)) :=
  fun g n y => (Q.at_twist _ _ g n y).symm

variable (T : I.Table F j ht E Y u v J' side c₀ n)

theorem lift (mem : ∀ g, ∀ H ⊂ D, ∃ y ∈ Q.space,
    π^offset • (T.cut.raw g H).val = π^scale • y) :
    Nonempty ((B).Realization F j ht side E Y u v J' n) := by
  apply (B).of_mem F j ht side E Y u v J' T
  intro g H hh
  obtain ⟨y,hy,he⟩ := mem g H hh
  exact ⟨⟨y,hy⟩,he⟩

theorem lift_of_le (a : ℕ)
    (sub : ∀ x ∈ T.cut.lattice a, ∃ y ∈ Q.space, π^offset • x.val = π^scale • y) :
    Nonempty ((B).Realization F j ht side E Y u v J' n) :=
  lift I Q c₀ ξ offset scale depth le F j ht side E Y u v J' T
    (fun g H hh => sub _ (T.cut.contains a g H hh))

include T in
theorem unchanged_lift (ξ : level I.index.operator 1 ≃+ R) :
    Nonempty ((unchanged I c₀ ξ).Realization F j ht side E Y u v J' n) := by
  apply (unchanged I c₀ ξ).of_mem F j ht side E Y u v J' T
  exact fun g H _ => ⟨T.cut.raw g H,rfl⟩

end Transport
end QAProbe.Native
#print axioms QAProbe.Native.Transport.cleared
#print axioms QAProbe.Native.Transport.unchanged
#print axioms QAProbe.Native.Transport.target_at
#print axioms QAProbe.Native.Transport.lift
#print axioms QAProbe.Native.Transport.lift_of_le
#print axioms QAProbe.Native.Transport.unchanged_lift
