import MRField.Release.QAProbeClearing
import MRField.Release.QAProbeSlotFaces

/-! The raw replacement diagram for the actual options and two
coefficient lattices, using one Galois element for every copy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
namespace QAProbe.Slot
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

open MRChecks.Relabel MRChecks.Differences MRChecks.Raw
open MRChecks.Replacement
open QAProbe.Native
variable (q u : MRChecks.Tags.Vertex (Fin l)) (w : F.Vertex)
    (B : ∀ i, Bool → Bool → F.OptionAt i) (j : Slots l)

local notation "N" => node q u w B j
local notation "Y₀" => copies q u w B
local notation "H" => j.image Prod.fst
local notation "J₀" => Finset.toList (tags q u j)
local notation "φ" => Arch.group k
local notation "base₀" => fun _ : Tag (Fin l) => (none : Option Bool)
local notation "A₀" => lift (lo (ι := Fin l))
local notation "A₁" => lift (hi (ι := Fin l))

variable {V U V' U' R : Type} [AddCommGroup V] [AddCommGroup U]
    [AddCommGroup V'] [AddCommGroup U'] [AddCommGroup R]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U]
    [Module (Coeff.O p t) V'] [Module (Coeff.O p t) U']
    {D : Column F V U R} (Q : D.Clearing)
    (g : GK (Arch.number k))

abbrev integral (a x : Tag (Fin l) → Option Bool) :=
  Column.Clearing.lifted (D := D) (N a) (N x) H g

theorem ordered (act : active W j) (a x : Tag (Fin l) → Option Bool)
    (fit : D.Fits (N a) (N x) H) :
    Q.denom (#H) (integral q u w B j (D := D) g a x) =
      delta a J₀ (fun z => Q.point (N z) ((φ).symm g)) x :=
  (Q.arithmetic _ _ _ g fit).trans
    (node_delta q u w B act a x (fun y => Q.point y ((φ).symm g))).symm

variable {X : Column F V U W.V} {Y : Column F V' U' W.W}
    (L : X.Clearing) (R₀ : Y.Clearing)

def both (a x : Tag (Fin l) → Option Bool) : U × U' :=
  (integral q u w B j (D := X) g a x,integral q u w B j (D := Y) g a x)

def pair (a : Tag (Fin l) → Option Bool) : U × U' :=
  (L.point (N a) ((φ).symm g),R₀.point (N a) ((φ).symm g))

theorem pair_ordered (act : active W j) (a x : Tag (Fin l) → Option Bool)
    (fit : X.Fits (N a) (N x) H ∧ Y.Fits (N a) (N x) H) :
    ((L.denom (#H)).prodMap (R₀.denom (#H)))
      (both q u w B j g (X := X) (Y := Y) a x) =
    delta a J₀ (pair q u w B j g L R₀) x := by
  apply Prod.ext
  · exact (ordered q u w B j L g act a x fit.1).trans
      (Delta.additive a x J₀ (pair q u w B j g L R₀) (AddMonoidHom.fst U U')).symm
  exact (ordered q u w B j R₀ g act a x fit.2).trans
    (Delta.additive a x J₀ (pair q u w B j g L R₀) (AddMonoidHom.snd U U')).symm

variable (T : Design F W)
    (model : ∀ w v g I, T.val w v g I = (X.coeff w v g I,Y.coeff w v g I))

include model in
theorem reduced (a x : Tag (Fin l) → Option Bool)
    (fit : X.Fits (N a) (N x) H ∧ Y.Fits (N a) (N x) H) :
    T.val (N a) (N x) g H =
      (X.red.prodMap Y.red) (both q u w B j g (X := X) (Y := Y) a x) :=
  (model _ _ _ _).trans (Prod.ext
    (Column.Clearing.read _ _ _ g fit.1).symm
    (Column.Clearing.read _ _ _ g fit.2).symm)

def raw (T : Design F W)
    (model : ∀ w v g I, T.val w v g I = (X.coeff w v g I,Y.coeff w v g I))
    (act : active W j) (Z : Observation W)
    (member : ∀ z ∈ corners lo hi J₀, T.span (Y₀ z) ≤ Z)
    (old : ∀ z ∈ corners lo hi J₀,
      X.Fits w (N (lift z)) H ∧ Y.Fits w (N (lift z)) H)
    (new : X.Fits (N A₀) (N A₁) H ∧ Y.Fits (N A₀) (N A₁) H) :
    MRChecks.Replacement.Raw (tags q u) Z j (T.val (N A₀) (N A₁) g H) where
  W := U × U'
  scale := (L.denom (#H)).prodMap (R₀.denom (#H))
  reg := fun _ _ h => Prod.ext (L.regular _ (congrArg Prod.fst h))
    (R₀.regular _ (congrArg Prod.snd h))
  reduce := X.red.prodMap Y.red
  point := pair q u w B j g L R₀
  joint z := T.joint (Y₀ z) g
  member z hz := member z hz (Submodule.subset_span (Set.mem_range_self g))
  misses := misses q u w B T g
  old z := both q u w B j g (X := X) (Y := Y) base₀ (lift z)
  new := both q u w B j g (X := X) (Y := Y) A₀ A₁
  old_eq z hz := pair_ordered q u w B j g L R₀ act _ _ (by rw [base]; exact old z hz)
  new_eq := pair_ordered q u w B j g L R₀ act _ _ new
  old_val z hz := by
    rw [joint q u w B T act]
    have he := reduced q u w B j g T model base₀ (lift z)
      (by rw [base]; exact old z hz)
    rw [base] at he
    exact he
  new_val := reduced q u w B j g T model _ _ new

end QAProbe.Slot
#print axioms QAProbe.Slot.ordered
#print axioms QAProbe.Slot.pair_ordered
#print axioms QAProbe.Slot.reduced
#print axioms QAProbe.Slot.raw
