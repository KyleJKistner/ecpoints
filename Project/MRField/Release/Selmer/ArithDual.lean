import MRField.Release.Selmer.ArithDualCD
import MRField.Release.Selmer.ArithDualEuler
import MRField.Release.Selmer.ProjectiveTablesRing

/-!
# Arithmetic interface for the mixed trace model

Only ordinary cohomology appears in the residual duality hypotheses.
The local and compact adjoints are formed with values in scalar H² and
compact H³ respectively, before applying any local invariant. The
coefficient data enter through a single class with nonzero reduced
invariant. No choice of comparison on cochains is an input.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ScalarRealization ScalarRealization.Compact Subcomplex ContinuousTail

universe u
variable {k W : Type u} {Γ S : Type*} [Field k] [Group Γ] [Fintype S]
  [AddCommGroup W] [Module k W] {N : Γ → Filter Γ} {A : Sites Γ S}
  {O : ∀ v, A.D v → Filter (A.D v)} {L : Γ →* Module.End k W}
  {χ : Γ →* k} (G : Diagram A L N O)

omit [Fintype S] in
theorem fixed_of_silent (c : ∀ v, LocalComparison (G.pos v))
    (v : S) (silent : (G.pos v).u0 = ⊥) (x : W) (hx : ∀ g, L g x = x) : x = 0 := by
  have h := (c v).zero x (by funext g; exact sub_eq_zero.mpr (hx _))
  rwa [silent,Submodule.mem_bot] at h

variable [StarRing k] [TrivialStar k] {f : Translation.Form k W}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

/-- Ordinary field results at the given sites. These hypotheses do not
mention integral coefficients or the auxiliary extension of the trace.
The bound on the local dimensions refers to the actual positive images. -/
structure Cohomology (G : Diagram A L N O)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (H : Conditions χ N) (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
    (I : ∀ v, (K v).H2 →ₗ[k] k) : Prop where
  glcd : CD k N
  loccd : ∀ v, CD k (O v)
  reciprocal : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0
  exactness : Exact H K G.loc I
  invariant : ∀ v, Function.Injective (I v)
  tate : ∀ v, Function.Injective (localCup (G.action v) (K v) (f := f)
    (fun g => sim (A.loc v g)))
  pt : Function.Bijective (compactCup G sim)
  restriction : Function.Surjective (restrictionH2 G)
  finite : ∀ v, FiniteDimensional k (HAt A L O v)
  dims : ∀ v, Module.finrank k (HAt A L O v) ≤ 2 * Module.finrank k (positiveAt G v)

open Module

set_option maxHeartbeats 650000 in
/-- An alternative using the ordinary global Euler characteristic and
one local Euler characteristic at each site. The defect e is one at
the p-adic site and zero elsewhere in the self-dual plane case.
The compact adjoint is only assumed injective. Its surjectivity and
surjectivity of localization in degree two both follow. -/
theorem Cohomology.of_euler [Finite k]
    [FiniteDimensional k (PlaceH1 L N)] [FiniteDimensional k (H2 G)]
    [∀ v, FiniteDimensional k (HAt A L O v)]
    [∀ v, FiniteDimensional k (LocalH2 G v)]
    (H : Conditions χ N) (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
    (I : ∀ v, (K v).H2 →ₗ[k] k)
    (glcd : CD k N) (loccd : ∀ v, CD k (O v))
    (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
    (ex : Exact H K G.loc I) (hi : ∀ v, Function.Injective (I v))
    (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := f) (fun g => sim (A.loc v g))))
    (pt : Function.Injective (compactCup G sim))
    (e : S → ℕ)
    (glEuler : finrank k (PlaceH1 L N) = finrank k (H2 G) + ∑ v, e v)
    (locEuler : ∀ v, finrank k (HAt A L O v) = 2 * (finrank k (LocalH2 G v) + e v))
    (positive : ∀ v, finrank k (LocalH2 G v) + e v ≤ finrank k (positiveAt G v)) :
    Cohomology G sim H K I := by
  letI : FiniteDimensional k (LocalH1 A L O) := finite_of_places A L O
  let σ := Data.ofLocal A H K G.loc I recip
  have tate : Function.Injective (localAdjoint G.action σ.base_descends sim) :=
    (adjoint_injective_iff G.action σ.base_descends sim).mpr
      (nondegenerate_of_places f σ (placeDual H sim G K I recip hi dual))
  have detect : ∀ z ∈ Z A χ N O, σ.base z = 0 → z ∈ B A χ N O :=
    fun _ => scalar_kernel H K G.loc I recip (scalar_CD H glcd) ex
  have hloc : finrank k (LocalH1 A L O) = 2 * (finrank k (∀ v, LocalH2 G v) + ∑ v, e v) := by
    letI : ∀ v, Free k (HAt A L O v) := fun _ => by infer_instance
    letI : ∀ v, Free k (LocalH2 G v) := fun _ => by infer_instance
    rw [(localEquiv A L O).finrank_eq,finrank_pi_fintype,finrank_pi_fintype,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => locEuler v)
  obtain ⟨onto,perfect⟩ := duality_of_defect G σ.base_descends sim detect pt tate _ glEuler hloc
  exact {
    glcd := glcd
    loccd := loccd
    reciprocal := recip
    exactness := ex
    invariant := hi
    tate := dual
    pt := perfect
    restriction := onto
    finite := fun _ => inferInstance
    dims := fun v => (locEuler v).le.trans (Nat.mul_le_mul_left 2 (positive v)) }

end Selmer.ArithDual

namespace Selmer.MixedTrace.Data.Input
open ArithDual ContinuousFibre ResidualRows Boundary Subcomplex

universe u
variable {B V Γ S : Type*} {k W : Type u}
  [CommRing B] [StarRing B] [Finite B] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module k W] [Finite W]
  [Group Γ] [Fintype S] {A : Sites Γ S}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End B V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form B V} {f₀ : Translation.Form k W}
  {χ : Γ →* B} {χ₀ : Γ →* k} {p : V →+ W}
  {n : ℕ} {ω : Γ →* ZMod n}
  (T : Data A ω N O) (hn : 0 < n) (φ : ZMod n →+* B)
  (red : Chart.Transition p f χ f₀ χ₀ L L₀)
  (charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

include red sim in
omit [Finite B] [Finite k] [TrivialStar k] [Finite W] in
theorem residual_sim (g : Γ) (x y : W) :
    f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y := by
  obtain ⟨a,rfl⟩ := red.onto x
  obtain ⟨b,rfl⟩ := red.onto y
  rw [← red.act,← red.act,← red.pair,← red.pair,sim,map_mul,red.char]

include red in
omit [Finite B] [Finite k] [Finite W] in
/-- For a nonzero reduced Weil form, comparison of the right scalar
actions forces the involution on the residue quotient to be trivial. -/
theorem fix_of_pair (x y : W) (nz : f₀.pair x y ≠ 0) (r : B) :
    red.ρ (star r) = red.ρ r := by
  obtain ⟨a,rfl⟩ := red.onto x
  obtain ⟨b,rfl⟩ := red.onto y
  apply mul_right_cancel₀ nz
  have e := red.pair a (r • b)
  rw [f.smul_right,map_mul,red.pair,red.smul,f₀.smul_right,star_trivial (red.ρ r)] at e
  exact e

set_option maxHeartbeats 650000 in
/-- Constructor from the ordinary local Tate and compact Poitou–Tate
adjoints, the scalar reciprocity sequence and a single integral witness.
For a silent site the invariant condition follows from fixed_of_silent. -/
theorem of_cohomology
    (character : ∀ g, φ (ω g) = χ g)
    (units : ∀ r, red.ρ r ≠ 0 → IsUnit r) (odd : (2 : k) ≠ 0)
    (kernel : ∀ x, p x = 0 → x ∈ RingHom.ker red.ρ • (⊤ : Submodule B V))
    (fix : ∀ r, red.ρ (star r) = red.ρ r)
    (fixed : ∀ w, (∀ g, L₀ g w = w) → w = 0)
    {H : ScalarRealization.Conditions χ₀ N}
    {K : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v)}
    {I : ∀ v, (K v).H2 →ₗ[k] k}
    (D : Cohomology G (residual_sim red sim) H K I)
    (v : S) (z : cycles (ω.comp (A.loc v)) (O v)) (nz : red.ρ (φ (T.inv v z)) ≠ 0) :
    T.Input hn φ red charts := by
  let θ := red.ρ.comp φ
  have char : ∀ g, θ (ω g) = χ₀ g :=
    fun g => (congrArg red.ρ (character g)).trans (red.char g)
  have kill : Descends A χ₀ (T.trace hn θ) N O := by
    have e : θ.toMonoidHom.comp ω = χ₀ := MonoidHom.ext char
    rw [← e]
    exact T.descends hn θ
  obtain ⟨y,hy,ny⟩ := witness T hn θ char v z nz
  have detect := trace_kernel H K G.loc I D.reciprocal D.exactness (scalar_CD H D.glcd)
    kill hy ny
  obtain ⟨compact,glob⟩ := duality_of_bijective G (residual_sim red sim) detect kill hy ny D.pt
  have cd := field_CD charts.residualTail D.glcd D.loccd
  exact {
    character := character
    nil := ⟨_,ProjectiveTables.JetRing.ker_nilpotent units⟩
    odd := odd
    kernel := kernel
    fix := fix
    sim := sim
    fixed := fixed
    finite := D.finite
    dims := D.dims
    tateDual := tate_of_cohomology H K G.loc I D.reciprocal G (residual_sim red sim)
      detect D.invariant D.tate
    compact := compact
    globalDual := glob
    topDual := top_of_restriction G (cd.gl 0) D.restriction
    cd := cd }

/-- At a silent site the charts supply invariant vanishing. Nonvanishing
of the Weil form replaces compatibility of the involutions. -/
theorem of_silent
    (character : ∀ g, φ (ω g) = χ g)
    (units : ∀ r, red.ρ r ≠ 0 → IsUnit r) (odd : (2 : k) ≠ 0)
    (kernel : ∀ x, p x = 0 → x ∈ RingHom.ker red.ρ • (⊤ : Submodule B V))
    (x y : W) (nonzero : f₀.pair x y ≠ 0)
    (s : S) (silent : (G.pos s).u0 = ⊥)
    {H : ScalarRealization.Conditions χ₀ N}
    {K : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v)}
    {I : ∀ v, (K v).H2 →ₗ[k] k}
    (D : Cohomology G (residual_sim red sim) H K I)
    (v : S) (z : cycles (ω.comp (A.loc v)) (O v)) (nz : red.ρ (φ (T.inv v z)) ≠ 0) :
    T.Input hn φ red charts :=
  of_cohomology T hn φ red charts sim character units odd kernel (fix_of_pair red x y nonzero)
    (fixed_of_silent G (fun i => (charts i).compare) s silent) D v z nz

end Selmer.MixedTrace.Data.Input

#print axioms Selmer.ArithDual.fixed_of_silent
#print axioms Selmer.ArithDual.Cohomology.of_euler
#print axioms Selmer.MixedTrace.Data.Input.residual_sim
#print axioms Selmer.MixedTrace.Data.Input.of_cohomology
#print axioms Selmer.MixedTrace.Data.Input.fix_of_pair
#print axioms Selmer.MixedTrace.Data.Input.of_silent
