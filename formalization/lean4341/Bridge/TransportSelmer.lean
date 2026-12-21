import Bridge.TransportClasses

/-!
# Change of basis for residual Selmer classes

The same cochain equivalence identifies the local dimensions, the
positive dimensions, the global Selmer quotient and any chosen basis.
Agreement of local conditions is tested only on continuous cocycles.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700

namespace ECPoints.Global.Transport
open Function Filter Module
open Selmer Primitive Bar Boundary ContinuousFibre ResidualRows

variable {k V W Γ : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Group Γ]
    {μ : Γ →* Module.End k V} {ν : Γ →* Module.End k W}
    (f : V ≃ₗ[k] W) (act : ∀ g x, f (μ g x) = ν g (f x))
    (N : Γ → Filter Γ)

variable {N} {S : Type*} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  (G : Diagram A μ N O) (J : Diagram A ν N O)
  (images : ∀ v, ∀ z : placeCycles (μ.comp (A.loc v)) (O v),
    z.val ∈ localImage (G.pos v) ↔ f ∘ z.val ∈ localImage (J.pos v))


include act in
theorem local_action (v : S) (g : A.D v) (x : V) :
    f ((μ.comp (A.loc v)) g x) = (ν.comp (A.loc v)) g (f x) := act _ x

def atPlace (v : S) : HAt A μ O v ≃ₗ[k] HAt A ν O v :=
  classes f (local_action (A := A) f act v) _

def atPositive (v : S) : positiveAt G v ≃ₗ[k] positiveAt J v :=
  positives f (local_action (A := A) f act v) (images v)

include act images in
theorem dims (d : ∀ v, finrank k (HAt A ν O v) ≤ 2 * finrank k (positiveAt J v)) (v : S) :
    finrank k (HAt A μ O v) ≤ 2 * finrank k (positiveAt G v) := by
  rw [(atPlace (A := A) (O := O) f act v).finrank_eq,(atPositive f act G J images v).finrank_eq]
  exact d v

include act images in
theorem half (d : ∀ v, finrank k (HAt A ν O v) = 2 * finrank k (positiveAt J v)) (v : S) :
    finrank k (HAt A μ O v) = 2 * finrank k (positiveAt G v) := by
  rw [(atPlace (A := A) (O := O) f act v).finrank_eq,(atPositive f act G J images v).finrank_eq]
  exact d v

include act in
theorem fixed (h : ∀ y, (∀ g, ν g y = y) → y = 0) (x : V) (hx : ∀ g, μ g x = x) : x = 0 :=
  (map_eq_zero_iff _ f.injective).mp (h (f x) (fun g => by rw [← act,hx]))

include act images in
theorem selmer_iff (z : Γ → V) : z ∈ selmerCycles G ↔ f ∘ z ∈ selmerCycles J := by
  constructor
  · rintro ⟨lc,hz,loc⟩
    have d := (cycles_iff f act N z).mp ⟨lc,hz⟩
    exact ⟨d.1,d.2,fun v => (images v (FibreSubgroup.restrictCycles G v ⟨z,lc,hz⟩)).mp (loc v)⟩
  · rintro ⟨lc,hz,loc⟩
    have d := (cycles_iff f act N z).mpr ⟨lc,hz⟩
    exact ⟨d.1,d.2,fun v => (images v (FibreSubgroup.restrictCycles G v ⟨z,d⟩)).mpr (loc v)⟩

def selmerCyclesEquiv : selmerCycles G ≃ₗ[k] selmerCycles J :=
  (functions f Γ).ofSubmodules _ _ (map_eq _ (selmer_iff f act G J images))


theorem boundary_iff (z : selmerCycles G) :
    z ∈ LinearMap.range (globalBoundary G) ↔ ∃ x, z.val = d0 μ x :=
  ⟨fun ⟨x,h⟩ => ⟨x,(congrArg Subtype.val h).symm⟩,
   fun ⟨x,h⟩ => ⟨x,Subtype.ext h.symm⟩⟩

def selmer : GlobalSelmer G ≃ₗ[k] GlobalSelmer J :=
  Submodule.Quotient.equiv _ _ (selmerCyclesEquiv f act G J images) (by
    apply map_eq
    intro z
    rw [boundary_iff,boundary_iff]
    exact principal_iff f act z.val)

theorem selmer_class (z : selmerCycles G) :
    selmer f act G J images (classOfGlobal G z) =
      classOfGlobal J (selmerCyclesEquiv f act G J images z) := rfl

def fromBasis {t : Type*} (b : Basis t k (GlobalSelmer J)) : Basis t k (GlobalSelmer G) :=
  b.map (selmer f act G J images).symm

theorem fromBasis_apply {t : Type*} (b : Basis t k (GlobalSelmer J)) (i : t) :
    selmer f act G J images (fromBasis f act G J images b i) = b i := by
  rw [fromBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]

end ECPoints.Global.Transport

#print axioms ECPoints.Global.Transport.half
#print axioms ECPoints.Global.Transport.selmer
#print axioms ECPoints.Global.Transport.fromBasis_apply
