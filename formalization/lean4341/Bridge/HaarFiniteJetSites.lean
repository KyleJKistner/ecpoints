import Bridge.PrimeOldStage

/-!
# Site inclusions for a single pair

The Kummer correction is indexed by the rational primes used earlier.
It is unchanged when the same finite set is read in the old support or
in that support enlarged by the two new primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Global ECPoints.Global.Prime
open ECPoints.Global.Prime.Excision Marked.FieldModel
open ECPoints.Global.NorthBridge
open scoped Classical

variable {p : Nat.Primes} {t s : Set Nat.Primes}

def sitesWithin (U : Finset Nat.Primes) (h : (↑U : Set Nat.Primes) ⊆ t) :
    Finset t :=
  U.attach.map (⟨fun x : U => (⟨x.val, h x.property⟩ : t),
    fun _ _ e => Subtype.ext (congrArg (fun v : t => v.val) e)⟩ : ↥U ↪ ↥t)

theorem sitesWithin_mem (U : Finset Nat.Primes) (h : (↑U : Set Nat.Primes) ⊆ t) (v : t) :
    v ∈ sitesWithin U h ↔ v.val ∈ U := by
  rw [sitesWithin, Finset.mem_map]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact w.property
  · intro hv
    exact ⟨⟨v.val, hv⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

theorem sitesWithin_map (i : t ⊆ s) (U : Finset Nat.Primes)
    (ht : (↑U : Set Nat.Primes) ⊆ t) (hs : (↑U : Set Nat.Primes) ⊆ s) :
    (sitesWithin U ht).map (Prime.old i) = sitesWithin U hs := by
  ext v
  rw [sitesWithin_mem, Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (sitesWithin_mem U ht w).mp hw
  · intro hv
    let w : t := ⟨v.val, ht hv⟩
    exact ⟨w, (sitesWithin_mem U ht w).mpr hv, Subtype.ext rfl⟩

structure JetSites (p : Nat.Primes) where
  earlier : Set Nat.Primes
  aux : Prime.Marks earlier
  hp : p ∈ earlier
  previous : Finset Nat.Primes
  contains : (↑previous : Set Nat.Primes) ⊆ earlier
  left : Nat.Primes
  right : Nat.Primes
  distinct : left ≠ right
  fresh₀ : left ∉ earlier
  fresh₁ : right ∉ earlier
  split : ∀ q, q ∈ previous ∨ q = left ∨ q = right → p.val ∣ q.val - 1

namespace JetSites
variable (J : JetSites p)

def enlarged : Set Nat.Primes := insert J.left (insert J.right J.earlier)

theorem keep : J.earlier ⊆ J.enlarged :=
  fun _ h => Or.inr (Or.inr h)

def marks : Prime.Marks J.enlarged :=
  ⟨⟨J.left, Or.inl rfl⟩, ⟨J.right, Or.inr (Or.inl rfl)⟩,
    fun h => J.distinct (congrArg Subtype.val h)⟩

def old : Finset J.earlier := sitesWithin J.previous J.contains

def prior : Finset J.enlarged := sitesWithin J.previous (J.contains.trans J.keep)

theorem selected_iff (v : J.enlarged) :
    selected J.marks J.prior v ↔ v.val ∈ J.previous ∨ v.val = J.left ∨ v.val = J.right := by
  simp only [selected, prior, sitesWithin_mem, Subtype.ext_iff, marks]

def stage : Prefix.Stage p J.marks where
  earlier := J.earlier
  marks := J.aux
  keep := J.keep
  hp := J.hp
  fresh₀ := J.fresh₀
  fresh₁ := J.fresh₁
  prior := J.prior
  apart := by
    intro v
    have hv := J.contains ((sitesWithin_mem _ _ v.val).mp v.property)
    exact ⟨fun h => J.fresh₀ (show J.marks.q₀.val ∈ J.earlier from
      Eq.mp (congrArg (fun y : J.enlarged => y.val ∈ J.earlier) h) hv),
      fun h => J.fresh₁ (show J.marks.q₁.val ∈ J.earlier from
      Eq.mp (congrArg (fun y : J.enlarged => y.val ∈ J.earlier) h) hv)⟩
  split v h := J.split _ ((J.selected_iff v).mp h)
  retained := by
    intro v _ h₀ h₁
    rcases v.property with h | h | h
    · exact (h₀ (Subtype.ext h)).elim
    · exact (h₁ (Subtype.ext h)).elim
    · exact h

/-- The precise finite-set identity used by History.compatible. -/
theorem old_set : J.old.map (Prime.old J.stage.keep) = J.stage.prior :=
  sitesWithin_map J.keep J.previous J.contains (J.contains.trans J.keep)

theorem quiet {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : ∀ q, q ∈ J.previous ∨ q = J.left ∨ q = J.right → Quiet E p q)
    (v : J.enlarged) (hv : selected J.marks J.stage.prior v) : Quiet E p v.val :=
  h v.val ((J.selected_iff v).mp hv)

end JetSites
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.sitesWithin_map
#print axioms ECPoints.Conductor.HaarFinite.JetSites.stage
#print axioms ECPoints.Conductor.HaarFinite.JetSites.old_set
