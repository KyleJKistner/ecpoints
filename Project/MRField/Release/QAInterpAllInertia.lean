import MRField.Release.QAInterpProper
import MRField.Release.QAInterpScaled

/-! Inertia at an arbitrary prolongation, in both the host Galois
group and the complex marking. The prime and the prolongation may
be specified after the raw polynomial is given. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d q : ℕ}

theorem inertia_all (w : Site k) (clear : Frobenius.Clear (Arch.number k) w.resPrime)
    (P : SAV.GK k → Prop)
    (test : ∀ D : Marks k, ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, P g)
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val) (above : finPlace (Arch.number k) ι = w)
    (g : GK (Arch.number k)) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    P ((Arch.group k).symm g) := by
  have he : w.resPrime = q :=
    (congrArg FinPlace.resPrime above.symm).trans (Subtype.ext (resPrime_finPlace _ _))
  subst q
  obtain ⟨D,he,_⟩ := site_marks ι above clear
  exact test D _ ⟨g,by rwa [he],rfl⟩

variable
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (side : Bool)
  (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (c₀ : Trace A p t)
  (J' : Finset (Fin l))
  (raw : SAV.GK k → Finset (Fin l) → Trace A p t)
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "Z" => fun S => F.corner Y (vertex u v S)

local notation "box" => insert j J'
variable
  (read : ∀ g, ∀ H ⊂ insert j J', eval (Coeff.pi p t) (raw g) H =
      panelShift F j ht side Y u v c₀ H g)
  (hit : ∀ S ⊂ insert j J', F.favorable (F.corner Y (vertex u v S)))
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (vertex u v S)) =
      F.color (F.corner Y (vertex u v ∅)))

include read hit in
theorem raw_all_inertia (reserve : bad A p ⊆ s.S)
    (H : Finset (Fin l)) (hh : H ⊂ box) {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hw : finPlace (Arch.number k) ι ∉ faceSites F Y u v ∅ H)
    (g : GK (Arch.number k)) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    raw ((Arch.group k).symm g) H = 0 := by
  let w := finPlace (Arch.number k) ι
  have hs : w ∉ s.S := fun h => hw (.inl (.inl h))
  exact inertia_all w ((s.safe _ hs).below h) (fun g => raw g H = 0)
    (fun D => raw_unramified F j ht side Y u v c₀ J' raw read hit D reserve H hh w hw)
    ι rfl g hg

include read hit in
theorem scaled_all_inertia (reserve : bad A p ⊆ s.S)
    {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (f : Trace A p t →ₗ[Coeff.O p t] V) (inc : P →ₗ[Coeff.O p t] V)
    (reg : regular (Coeff.pi p t) V) (inj : Function.Injective inc)
    (h₀ : ℕ) (z : SAV.GK k → Finset (Fin l) → P)
    (scaled : ∀ g, ∀ H ⊆ box, f (raw g H) = Coeff.pi p t ^ h₀ • inc (z g H))
    (H : Finset (Fin l)) (hh : H ⊂ box) {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hw : finPlace (Arch.number k) ι ∉ faceSites F Y u v ∅ H)
    (g : GK (Arch.number k)) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    z ((Arch.group k).symm g) H = 0 :=
  Scaled.zero f inc reg inj _ raw z scaled _ H (Finset.ssubset_iff_subset_ne.mp hh).1
    (raw_all_inertia F j ht side Y u v c₀ J' raw read hit reserve H hh ι hw g hg)

end QAInterp
#print axioms QAInterp.inertia_all
#print axioms QAInterp.raw_all_inertia
#print axioms QAInterp.scaled_all_inertia
