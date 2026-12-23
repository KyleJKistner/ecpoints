import MRField.Release.QAProbeBatch
import MRField.MarkedGrid

/-! A stagewise criterion in terms of uncentered old cochains.
The anchor and the fresh mark use the same test map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
namespace QAProbe
open MRField MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Finset
open MRChecks.Layout MRChecks.Tags MRChecks.Relabel
open MRField.Arrays MRField.Phase
open scoped Classical

namespace Catalogue
variable {L : IntermediateField ℚ ℂ}

def Includes (C D : Catalogue L) := ∀ e b, D.contains e b → C.contains e b

theorem self (C : Catalogue L) : C.Includes C := fun _ _ => id

/-- Simultaneous use by finitely many frames with different budgets. -/
def combine {I : Type} [Fintype I] (C : I → Catalogue L) : Catalogue L :=
  list (fun j : Σ i, (C i).Z => (C j.1).item j.2) (fun j => (C j.1).budget j.2)

theorem includes {I : Type} [Fintype I] (C : I → Catalogue L) (i : I) :
    (combine C).Includes (C i) := by
  rintro e b ⟨j,rfl,rfl⟩
  exact ⟨⟨i,j⟩,rfl,rfl⟩

end Catalogue

variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b ε : ℝ} {J l t : ℕ} {E : Character k → Prop}
  {T : Series s c E a b J ε} (D : T.Family l)
  (he : 0 < ε) (hn : 1 < n) (C : ℕ → Fin l → Catalogue L)
  {Γ Λ : Type} {W : Plan p l Λ}
  {q u : Vertex (Fin l)} {z : Fin l} {S : Finset (Tag (Fin l))}
  {F U₀ : Set (Records l Γ Λ)} {Ω : Set (Observation W)}
  (r : (D.rich he hn (menus D C)).Program Γ Λ)
  [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

local notation "K₀" => Arch.number k

/-- On eligible histories the single-box rule at each swap is the unshifted
top coefficient of one common old archive. On the whole sample the event F
tests equality of its fresh and anchor values. -/
def oldRule (batches : ∀ d, Batch (D.panels d) W t)
    (q u : Vertex (Fin l)) (z : Fin l) (anchor : ℕ)
    (S : Finset (Tag (Fin l))) (F U₀ : Set (Records l Γ Λ)) (Ω : Set (Observation W)) :=
  ∀ᶠ d in atTop,
    let R := (r d).rules ((D.rich he hn (menus D C)).event d)
    (C d z).Includes (batches d).catalogue ∧
    ∃ f : Options ((D.rich he hn (menus D C)).X d) → GK K₀ → ZMod p,
      (∀ v w, Coincide (S.erase (z,q z)) v w → f v = f w) ∧
      (∀ v, f v (test D he hn C d z (v z (q z))) = f v (test D he hn C d z (v z anchor)) ↔
        R.record v ∈ F) ∧
      ∀ v, R.record v ∈ U₀ → ∃ j : (batches d).Index,
        (batches d).Valid j ∧ ((batches d).data j).observed ∈ Ω ∧
        ∀ H ∈ W.J.powerset, ∀ g : GK L, f (permute _ (turns q u H) v) (incl h g) =
          ((batches d).data j).topAt (bits W.s.pads H,bits W.s.cells H) (incl h g)

variable {batches : ∀ d, Batch (D.panels d) W t} {anchor : ℕ}

theorem displayOld (hs : (z,q z) ∈ S) (ha : (z,anchor) ∈ S.erase (z,q z)) (hz : z ∉ W.J)
    (rule : oldRule D he hn C r batches q u z anchor S F U₀ Ω) :
    D.Displays he hn (menus D C) r (power n (Archive.bound W (Archive.precision W)))
      (cost n (Archive.bound W (Archive.precision W)) t s.S.card a) q u z S F U₀ W Ω := by
  apply displays D he hn C r hs hz
  filter_upwards [rule] with d hd
  obtain ⟨inc,f,old,ev,ok⟩ := hd
  let φ := test D he hn C d z
  let f₀ : Formula ((D.rich he hn (menus D C)).X d) (GK K₀) p q z S := {
    eval := fun v g => f v g - f v (φ (v z anchor))
    old := by
      intro v w hw
      rw [old _ _ hw,hw z anchor ha] }
  refine ⟨f₀,fun v => sub_eq_zero.trans (ev v),fun v hv => ?_⟩
  obtain ⟨j,hj,mem,agree⟩ := ok v hv
  let U := (batches d).data j
  have hr := (batches d).ready hj
  have good : U.ReadyAt (D.panels d) (C d z) (Archive.precision W) t :=
    ⟨hr.bounded,inc _ _ hr.listed,hr.continuous,hr.inertia,hr.old_places⟩
  refine ⟨U.atAnchor (φ (v z anchor)),Archive.recenter good _,mem,fun H hH g => ?_⟩
  have h₀ : z ∉ H := fun e => hz (mem_powerset.mp hH e)
  have at_z : permute ((D.rich he hn (menus D C)).X d) (turns q u H) v z anchor = v z anchor := by
    simp [permute,turns,h₀]
  let w := permute ((D.rich he hn (menus D C)).X d) (turns q u H) v
  change f w (incl h g) - f w (φ (w z anchor)) =
    U.topAt (bits W.s.pads H,bits W.s.cells H) (incl h g) - U.topAt (bits W.s.pads H,bits W.s.cells H) (φ (v z anchor))
  exact congrArg₂ (· - ·) (agree H hH g) ((congrArg (fun y => f w (φ y)) at_z).trans
    (agree H hH (Catalogue.point (D.panels d) (C d z) (hn := hn) (z := z) (v z anchor))))

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Predicate MeasureTheory
open scoped MeasureTheory
variable {K : Finset (Fin l)}
    {g : Filter ℕ} {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {base : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R₀ : Cut A' q base} {O : Record (Fin l) (Records l Γ Λ) Λ}
    {mask : Finset (Tag (Fin l))}

/-- The arithmetic part of StepData.grids, with the tag and observation
conditions on the supplied grid kept separate. -/
theorem gridData (frame : Frame R₀.aux q K) (eq : W.J = K.erase frame.z)
    (grid : MRChecks.Observed.Grid ((D.rich he hn (menus D C)).law r) g O R₀
      (⋂ i, moved q u (K.erase frame.z) i ⁻¹'
        MRChecks.Patch.test R₀.event q frame.a (old frame)) W)
    (skip : (frame.z,q frame.z) ∉ mask)
    (hm : MRChecks.Observed.eligible grid ∈ tests _ _ mask)
    (hs : (frame.z,q frame.z) ∈ S) (ha : (frame.z,frame.a frame.z) ∈ S)
    (rule : oldRule D he hn C r batches q u frame.z (frame.a frame.z) S F
      (MRChecks.Observed.eligible grid) (MRChecks.Observed.observed grid)) :
    D.GridData he hn (menus D C) r O R₀ g frame W F S u := by
  have hz : frame.z ∉ W.J := by rw [eq]; exact notMem_erase _ _
  have h₀ : (frame.z,frame.a frame.z) ∈ S.erase (frame.z,q frame.z) :=
    mem_erase.mpr ⟨fun e => frame.diff _ (congrArg Prod.snd e.symm),ha⟩
  exact ⟨_,_,mask,grid,power_ne _ _,cost_ge _ _ _ _ _,skip,hm,
    displayOld D he hn C r hs h₀ hz rule⟩

end QAProbe
#print axioms QAProbe.Catalogue.includes
#print axioms QAProbe.displayOld
#print axioms QAProbe.gridData
