import Bridge.PowerMarkedStrata
import Bridge.PowerBadConductor

/-!
# Tightness from observed labels and full-order split counts

A table uses only original marked objects. To charge the exceptional
fields it suffices that the base modulus times the selected primes
divides the actual conductor. Bad records can be omitted at their
original weight. No regularity estimate on redrawn fields is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

structure ObservedTable where
  ι : Type
  [finite : Fintype ι]
  w : ι → ℚ
  pos : ∀ i, 0 ≤ w i
  s : ι → RankStratum E p k
  rows : ∀ d : Σ i, (s i).A.Core, Fibre ((s d.1).A.Values (s d.1).I d.2)
  mark : Before rows → ↥(MarkedSpace G X)
  keep : Fits (old rows) mark (unitMass (MarkedSpace G X))
  dvd : ∀ x, (s x.1.1).A.completed (s x.1.1).B x.1.2.1 ∣
    kwConductor (fixedField (mark x).val)
  matchAt : ∀ x, (s x.1.1).A.SiteMatch (s x.1.1).D (s x.1.1).I x.1.2
    ((rows x.1).read x.2) (ℓ.comp (mark x).val.val)

attribute [instance] ObservedTable.finite

namespace ObservedTable
variable {E p k ℓ X} (A : ObservedTable E p k ℓ X)

def missing : ℚ := 1 - ∑ x, old A.rows x

def discrepancy : ℚ :=
  bill A.rows (fun d => A.w d.1 * (A.s d.1).A.coreWeight d.2)

def total : ℚ := ∑ i, A.w i * (A.s i).weight

def table : ArrayTable E p k ℓ X F (T X) where
  ι := A.ι
  w := A.w
  pos := A.pos
  s := A.s
  rows := A.rows
  R := exception F T X
  mark := A.mark
  keep := A.keep
  screen x hx := by
    rintro ⟨_,u,hu,ht,hd⟩
    exact hx ⟨u,hu,ht,hd.trans (A.dvd x)⟩
  matchAt x _ := A.matchAt x

theorem error_eq :
    (A.table F T).error =
      uniformProb (MarkedSpace G X) (exception F T X) +
        ((A.missing + A.discrepancy : ℚ) : ℝ) := rfl

end ObservedTable

variable (S : Finset Nat.Primes) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)

def ObservedCounts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℚ, ∀ᶠ X : ℝ in atTop, ∃ A : ObservedTable E p k ℓ X,
    (∀ i, (A.s i).tests F (T X) S) ∧ (∀ i, (A.s i).fits) ∧ A.total ≤ C ∧
    ((A.missing + A.discrepancy : ℚ) : ℝ) < ε

variable [Nontrivial G]
include hi hG covers in
theorem tight_of_observed (ht : Tendsto T atTop atTop)
    (h : ObservedCounts E p k ℓ F T S) :
    TightAt ℓ (family E p k odd ℓ) := by
  apply tight_of_resampled E p k odd hi hG ℓ
  intro ε hε
  obtain ⟨C,hC⟩ := h (ε/2) (half_pos hε)
  refine ⟨2,13/2*C,by norm_num,?_⟩
  have hbad := (Exclusion.marked F p odd hG T ht).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [hC,hbad] with X hx hb
  obtain ⟨A,hA,hf,hc,he⟩ := hx
  refine ⟨(A.table F T).counted odd hi S covers hA hf hc ?_⟩
  rw [A.error_eq]
  exact (add_lt_add hb he).trans_eq (add_halves ε)

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.ObservedTable.table
#print axioms ECPoints.Conductor.Primitive.tight_of_observed
