import MRField.Release.QAProbeNativeImage
import MRField.Release.QAProbeNativeRule

/-! Include every independently certified single sample and the
whole old archive. No bound on the menu is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Inflation Panel Catalogue
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

open IntermediateField MRField.Sites MRField.Euler
namespace Design
variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
    (D : Design F W)

abbrev Pairs :=
  {w : F.Vertex × F.Vertex // D.Single w.1 w.2}

omit [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] in
theorem finite_pairs : Finite (D.Pairs) := by
  have : ∀ j, Finite (F.OptionAt j) := F.option_finite
  unfold Pairs Experiment.Axes.Panel.Vertex
  infer_instance

def singles : Catalogue K :=
  let _ := D.finite_pairs
  let _ := Fintype.ofFinite (D.Pairs)
  Catalogue.list (fun w : D.Pairs => w.prop.entry) (fun _ => (Archive.precision W).factorial)

def withSingles : Catalogue K :=
  combine (fun b : Bool => if b then D.singles else D.batch.catalogue)

theorem covers_archive : (D.withSingles).Includes D.batch.catalogue :=
  includes (fun b : Bool => if b then D.singles else D.batch.catalogue) false

theorem covers_singles : (D.withSingles).Includes (D.singles) :=
  includes (fun b : Bool => if b then D.singles else D.batch.catalogue) true

theorem listed_single {u v : F.Vertex} (d : D.Single u v) :
    (D.singles).contains d.entry (Archive.precision W).factorial :=
  ⟨⟨⟨u,v⟩,d⟩,rfl,rfl⟩

abbrev singleOrder (W : Plan p l Λ) : ℕ := (Archive.precision W).factorial

structure CarriedSingle (M : Catalogue K) (u v : F.Vertex) where
  T : Probe F (Catalogue.marks F M) (power (p^(m+1)) (singleOrder W))
    (cost (p^(m+1)) (singleOrder W) 2 s.S.card a)
  primes : T.R = support F ![u,v]
  raw : T.D → ZMod p
  desc : ∀ g, raw (T.proj ((Catalogue.marks F M).q g)) = D.reading u v (incl h g)

variable {D} {M : Catalogue K} {u v : F.Vertex}
theorem Single.carry (d : D.Single u v) (inc : M.Includes (D.singles))
    (hi : i ≠ 0) :
    Nonempty (D.CarriedSingle M u v) := by
  obtain ⟨T,r,eq⟩ := M.small F (inc _ _ (D.listed_single d)) D.z ![u,v] hi
    d.order d.continuous d.quiet
  refine ⟨T,r,(fun z => D.reading u v (incl h (T.onto z).choose)),?_⟩
  intro g
  exact d.recover (eq _ _ (T.onto _).choose_spec)

omit [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] in
theorem CarriedSingle.read (R : D.CarriedSingle M u v) {hn : 1 < p^(m+1)}
    (w : F.Marked hn D.z (Catalogue.marks F M)) :
    R.raw (R.T.read w).val = D.reading u v (incl h (Catalogue.point F M w)) :=
  (congrArg R.raw (read_point F M R.T w).symm).trans (R.desc _)

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.finite_pairs
#print axioms QAProbe.Native.Design.covers_archive
#print axioms QAProbe.Native.Design.covers_singles
#print axioms QAProbe.Native.Design.listed_single
#print axioms QAProbe.Native.Design.Single.carry
#print axioms QAProbe.Native.Design.CarriedSingle.read
