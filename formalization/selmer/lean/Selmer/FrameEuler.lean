import Selmer.FrameFamily
import Selmer.WeilTowerSite
import Selmer.ArithInvTwo
/-!
# From ordinary cohomology and local calculations to one matrix

The compact adjoint is assumed injective. Neither its surjectivity nor
the surjectivity of degree-two restriction is supplied. Each local datum
uses the same tower for both the submodule and the cochain calculation.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)
  (prime : Function.Surjective (Int.cast : ℤ → k))

open Filter Primitive Bar ResidualRows ScalarRealization ScalarRealization.Compact
  Subcomplex ContinuousTail Module ArithDual Duality
variable {a d} (hp : Irreducible p) {r : ℕ} (bound : m ≤ (p-1)*r) (ha : HasDet a d)
variable [Finite k] {S : Type*} [Fintype S] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  {Q : FixedDiagram A N O (reduce a (C.fJ m)) ν}
  {G : Diagram A (action a C.ρ) N O}
  {ω : Γ →* ZMod (p^r)}
  {H : ScalarRealization.Conditions (smallChar C d) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C d).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}

variable {E : Type} [AddCommGroup E] {geom : Γ →* AddMonoid.End E}
  {W : KummerPreimage.Tower C.π (integral a) N geom} (c : W.Compatible)
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  {l : S → ℕ}
  (Y : WeilTower.Family c (atLevel C a ν m) (atResidue C a) Q G
      (transition C hm a ν d prime) (C.digits prime) hm l)
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained A O q M)
  [FiniteDimensional k (PlaceH1 (action a C.ρ) N)] [FiniteDimensional k (H2 G)]
  [∀ v, FiniteDimensional k (HAt A (action a C.ρ) O v)]
  [∀ v, FiniteDimensional k (LocalH2 G v)]

set_option maxHeartbeats 3500000 in
theorem via_euler (cover : AllPlaces.Cover q N M inertia)
    (large : 2 < p) (det : ∀ g, coeff C hp bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (lc : ∀ v, LC₁ (O v) (ω.comp (A.loc v)))
    (I' : ∀ v, ArithInv.H2 (ω.comp (A.loc v)) (O v) →ₗ[ZMod (p^r)] ZMod (p^r))
    (sum : ∀ x : ArithInv.H2 ω N, ∑ v, I' v (ArithInv.restriction G.loc ω v x) = 0)
    (v : S) (sur : Function.Surjective (I' v))
    (glcd : CD k N) (loccd : ∀ v, CD k (O v))
    (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0)
    (ex : Exact H K G.loc I) (hi : ∀ v, Function.Injective (I v))
    (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := form k) (fun g => small_sim C hm ν prime ha (A.loc v g))))
    (pt : Function.Injective (compactCup G (small_sim C hm ν prime ha)))
    (glEuler : finrank k (PlaceH1 (action a C.ρ) N) = finrank k (H2 G) + ∑ v, l v)
    (locEuler : ∀ v, finrank k (HAt A (action a C.ρ) O v) =
      2 * (finrank k (LocalH2 G v) + l v))
    (tate : ∀ v, finrank k (LocalH2 G v) ≤ finrank k (LinearMap.ker
      (FibreSubgroup.principal ((action a C.ρ).comp (A.loc v))))) :
    (2 ≤ m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    Simultaneous (inertia := inertia) C hm ν prime hp bound
      (ArithInv.ofH2 G.loc G.local_mul lc I' sum) Y.charts c Y.places b sites := by
  let trace := ArithInv.ofH2 G.loc G.local_mul lc I' sum
  obtain ⟨z,hz⟩ := ArithInv.ofH2_witness G.loc G.local_mul lc I' sum v sur
  have nz : C.residue hm (coeff C hp bound (trace.inv v z)) ≠ 0 := by
    change trace.inv v z = 1 at hz
    rw [hz,map_one,map_one]
    exact one_ne_zero
  have duality := ArithDual.Cohomology.of_euler G (small_sim C hm ν prime ha)
    H K I glcd loccd recip ex hi dual pt l glEuler locEuler (Y.positive tate)
  exact family C hm ν prime hp bound ha trace Y.charts c Y.places b sites
    cover large det s silent duality v z nz

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.via_euler
