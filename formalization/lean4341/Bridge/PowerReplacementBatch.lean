import Bridge.PowerReplacementLog

/-!
# Adding effective marked factors to a fixed assignment

Each marked factor is a character of the absolute Galois group
unramified outside its own prime. Its assigned label is effective
for that inertia character. Other factors can change its Frobenius
evaluation arbitrarily, with no effect on its assigned local data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 120000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (m : ℕ)

/-- A projected marking at a single selected position. -/
structure Entry where
  prime : Nat.Primes
  factor : GQ →* (C)
  label : (C)
  lc : IsLocallyConstant factor
  support : Unramified {prime} factor
  activeAt : prime ∈ active E p factor
  wide : width E p prime = 2
  effective : label ^ Nat.card (inertiaImage p d factor prime) = 1

/-- The fixed unselected data and a choice of all effective marks. -/
structure Batch where
  base : Assignment E p d
  item : Fin m → Entry E p d
  separate : Function.Injective (fun i => (item i).prime)
  fresh : ∀ i, (item i).prime ∉ base.kept

section
variable {p d}
variable {α β : GQ →* Multiplicative (ZMod (p.val^(d+1)))} {v : Nat.Primes}

theorem transfer_image (h : ∀ g ∈ inertia v, α (North.loc v g) = β (North.loc v g)) :
    inertiaImage p d α v = inertiaImage p d β v := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,(h g hg).symm⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,h g hg⟩

variable {G : Type} [CommGroup G] {a b : GQ →* G}
theorem transfer_activity (h : ∀ g ∈ inertia v, a (North.loc v g) = b (North.loc v g)) :
    v ∈ active E p a ↔ v ∈ active E p b := by
  have e : ramified v a ↔ ramified v b := by
    constructor
    · rintro ⟨g,hg,ne⟩
      exact ⟨g,hg,fun he => ne ((h g hg).trans he)⟩
    · rintro ⟨g,hg,ne⟩
      exact ⟨g,hg,fun he => ne ((h g hg).symm.trans he)⟩
  simp only [active,Set.mem_ofPred_eq,e]

end

namespace Batch
variable {E p d m} (B : Batch E p d m)

def place (i : Fin m) := (B.item i).prime
def seed : GQ →* (C) := B.base.seed * ∏ i, (B.item i).factor

theorem lc : IsLocallyConstant B.seed := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ g' in 𝓝 g, ∀ i, (B.item i).factor g' = (B.item i).factor g :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (B.item i).lc g
  filter_upwards [h,(IsLocallyConstant.iff_eventually_eq _).mp B.base.lc g] with x hx he
  simp only [seed,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,he,hx]

theorem quiet_base (i : Fin m) (g : GLoc (B.place i)) (hg : g ∈ inertia (B.place i)) :
    B.base.seed (North.loc (B.place i) g) = 1 := by
  by_contra ne
  have h := (B.item i).activeAt
  exact B.fresh i (B.base.covers _ (.inl ⟨h.1,⟨g,hg,ne⟩,h.2.2⟩))

theorem inertia_at (i : Fin m) (g : GLoc (B.place i)) (hg : g ∈ inertia (B.place i)) :
    B.seed (North.loc (B.place i) g) = (B.item i).factor (North.loc (B.place i) g) := by
  rw [seed,MonoidHom.mul_apply,B.quiet_base i g hg,one_mul,MonoidHom.finsetProd_apply,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ ne
  exact (B.item j).support _ (fun eq => ne (B.separate eq.symm)) g hg

theorem inertia_off {v : Nat.Primes} (hv : v ∉ Set.range B.place)
    (g : GLoc v) (hg : g ∈ inertia v) :
    B.seed (North.loc v g) = B.base.seed (North.loc v g) := by
  rw [seed,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,Finset.prod_eq_one,mul_one]
  intro i _
  exact (B.item i).support _ (fun h => hv ⟨i,h.symm⟩) g hg

theorem active_at (i : Fin m) : B.place i ∈ active E p B.seed :=
  (transfer_activity E (p := p) (B.inertia_at i)).mpr (B.item i).activeAt

theorem active_off {v : Nat.Primes} (hv : v ∉ Set.range B.place) :
    v ∈ active E p B.seed ↔ v ∈ active E p B.base.seed :=
  transfer_activity E (p := p) (B.inertia_off hv)

theorem outside {v : Nat.Primes} (hv : v ∈ B.base.kept) : v ∉ Set.range B.place := by
  rintro ⟨i,rfl⟩
  exact B.fresh i hv

end Batch
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Batch.inertia_at
#print axioms ECPoints.PowerLocal.Replacement.Batch.active_off
