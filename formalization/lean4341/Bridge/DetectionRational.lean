import Bridge.DetectionLoc
import Bridge.DetectionOrbits

/-!
# Counting direct decomposition orbits at arbitrary embeddings

The rational place is indexed by a prime, and the local group is the
full Galois group of the p-adic field. Changing local embeddings acts
on the transitive global set by a single permutation at each prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Filter Topology Function
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {t : Set Nat.Primes}
local notation "B" => (⊥ : IntermediateField ℚ ℂ)
local notation "T" => support B t
local notation "R" => GKS T
local notation "S" => support K t
local notation "π" => QuotientGroup.mk' (ramKernel S)
variable {U : Subgroup (GKS (support (⊥ : IntermediateField ℚ ℂ) t))}
  (eq : GK K = U.comap (pi t))
  (e : ∀ q : Nat.Primes, qbar →+* Qpbar q)
  {X : Type} [MulAction (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) X]
  [MulAction.IsPretransitive (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) X]
  (x : X) (hU : MulAction.stabilizer (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) x = U)


variable (X) in
abbrev localOrbits' (q : t) : Type :=
  letI := MulAction.compHom X (loc e t q.val)
  MulAction.orbitRel.Quotient (GQp q.val) X

variable (w : support (⊥ : IntermediateField ℚ ℂ) t)

def move : GQ := (exists_gq_comp (pointAt w.val) (e w.val.resPrime)).choose

lemma move_local (j : localGal B (pointAt w.val)) :
    pi t (move e w) * loc e t w.val.resPrime j.val =
      Procyclic.quotientLoc T (pointAt w.val) j * pi t (move e w) := by
  have h := (exists_gq_comp (pointAt w.val) (e w.val.resPrime)).choose_spec
  change (pointAt w.val).comp (move e w).toRingHom = e w.val.resPrime at h
  change pi t (move e w) * pi t (resQ (e w.val.resPrime) j.val) =
    pi t (resQ (pointAt w.val) j.val) * pi t (move e w)
  rw [← h,resQ_pre,← map_mul,← map_mul]
  group

variable (X) in
def localTransfer :
    localOrbits' e X ((primeSites e t).symm w) ≃ localOrbits X w := by
  refine Quotient.congr (MulAction.toPerm (β := X) (pi t (move e w))) ?_
  intro z y
  let := MulAction.compHom X (loc e t w.val.resPrime)
  let := MulAction.compHom X (Procyclic.quotientLoc T (pointAt w.val))
  change MulAction.orbitRel (GQp w.val.resPrime) X z y ↔
    MulAction.orbitRel (localGal B (pointAt w.val)) X
      (pi t (move e w) • z) (pi t (move e w) • y)
  rw [MulAction.orbitRel_apply,MulAction.orbitRel_apply]
  change (∃ g : GQp w.val.resPrime, loc e t w.val.resPrime g • y = z) ↔
    ∃ j : localGal B (pointAt w.val),
      Procyclic.quotientLoc T (pointAt w.val) j • (pi t (move e w) • y) = pi t (move e w) • z
  constructor
  · rintro ⟨g,rfl⟩
    let j : localGal B (pointAt w.val) := ⟨g,by rw [localGal_bot]; trivial⟩
    exact ⟨j,by rw [← mul_smul,← move_local e w j,mul_smul]⟩
  · rintro ⟨j,h⟩
    rw [← mul_smul,← move_local e w j,mul_smul] at h
    exact ⟨j.val,(MulAction.toPerm (β := X) (pi t (move e w))).injective h⟩


def allPlaces (emb : ∀ q : Nat.Primes, qbar →+* Qpbar q) :
    (Σ q : t, localOrbits' emb X q) ≃ S :=
  (Equiv.sigmaCongr (β₁ := fun w : T => localOrbits X w)
    (β₂ := fun q : t => localOrbits' emb X q) (primeSites emb t).symm
    (fun w => (localTransfer emb X w).symm)).symm.trans (placesEquiv eq x hU)

include eq hU in
theorem orbit_count' (emb : ∀ q : Nat.Primes, qbar →+* Qpbar q) [Fintype t] [Finite X] :
    (∑ q : t, Nat.card (localOrbits' emb X q)) = Nat.card S := by
  rw [← Nat.card_congr (allPlaces eq x hU emb)]
  exact Nat.card_sigma.symm

end ECPoints.Global.Detection
#print axioms ECPoints.Global.Detection.orbit_count'
