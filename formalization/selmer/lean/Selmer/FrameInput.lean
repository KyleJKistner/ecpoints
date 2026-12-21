import Selmer.FrameReduction
import Selmer.CycloScalar
/-!
# Constructing the mixed trace input in a two-dimensional frame

Use the actual scalar quotient at a power of p, the order-p unit,
and the residual trace on ordinary arithmetic cohomology.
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

variable (hp : Irreducible p) {r : ℕ} (bound : m ≤ (p-1)*r)
def coeff : ZMod (p^r) →+* C.R m :=
  (C.down bound).comp (C.scalar hp r)

def intoGroup (ι : Type*) [Fintype ι] [DecidableEq ι] : ZMod (p^r) →+* B C m ι :=
  (scalar _).comp (coeff C hp bound)

include hp in
omit [TrivialStar k] [StarRing k] [NeZero p] in
theorem odd (large : 2 < p) (hc : (p : k) = 0) : (2 : k) ≠ 0 := by
  intro h
  exact (Nat.not_le.mpr large) (Nat.le_of_dvd (by decide : 0 < 2)
    ((Cyclo.cast_zero_iff hp hc 2).mp (by simpa using h)))

omit [TrivialStar k] [StarRing k] in
theorem lift_pair (x y : Two → J) :
    scalar (Switches ι p) (C.fJ m ((form J).pair x y)) =
    (form (B C m ι)).pair (embed _ ((atLevel C a ν m).p x)) (embed _ ((atLevel C a ν m).p y)) := by
  change scalar (Switches ι p) (C.fJ m (x 0 * star (y 1) - x 1 * star (y 0))) =
    scalar _ (C.fJ m (x 0)) * star (scalar _ (C.fJ m (y 1))) -
    scalar _ (C.fJ m (x 1)) * star (scalar _ (C.fJ m (y 0)))
  simp only [map_sub,map_mul,C.starf,star_scalar]

omit [TrivialStar k] [StarRing k] in
theorem square (x : Two → J) :
    reduceV C hm ι (embed _ ((atLevel C a ν m).p x)) = (atResidue C a).p x :=
  funext fun i => reduce_scalar C hm (C.fJ m (x i))

variable {a d} (ha : HasDet a d)

include ha in
omit [TrivialStar k] [StarRing k] in
theorem sim (m : ℕ) (g : Γ) (x y : Two → B C m ι) :
    (form (B C m ι)).pair (universal (reduce a (C.fJ m)) ν g x)
      (universal (reduce a (C.fJ m)) ν g y) =
    (bigChar C d ι m) g * (form (B C m ι)).pair x y :=
  universal_sim ν (map_det (C.fJ m) ha (C.starf m)) g x y

include ha prime hm ν in
theorem small_sim (g : Γ) (x y : Two → k) :
    (form k).pair (action a C.ρ g x) (action a C.ρ g y) =
    smallChar C d g * (form k).pair x y :=
  MixedTrace.Data.Input.residual_sim (transition C hm a ν d prime) (sim C ν ha m) g x y

variable [Finite k] {S : Type*} [Fintype S] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  {Q : FixedDiagram A N O (reduce a (C.fJ m)) ν}
  {G : Diagram A (action a C.ρ) N O}
  {ω : Γ →* ZMod (p^r)} (trace : MixedTrace.Data A ω N O)
  (charts : Chart.Family (reduceV C hm ι) (RingHom.ker (ρ C hm ι))
    (form (B C m ι)) (bigChar C d ι m) (form k) (smallChar C d) Q.source G)
  {H : ScalarRealization.Conditions (smallChar C d) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C d).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}

set_option maxHeartbeats 3000000 in
theorem arithmetic_input
    (large : 2 < p) (det : ∀ g, coeff C hp bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (D : ArithDual.Cohomology G (small_sim C hm ν prime ha) H K I)
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (nz : C.residue hm (coeff C hp bound (trace.inv v z)) ≠ 0) :
    trace.Input (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r) (intoGroup C hp bound ι)
      (transition C hm a ν d prime) charts := by
  have hz : ρ C hm ι (intoGroup C hp bound ι (trace.inv v z)) ≠ 0 := by
    change ρ C hm ι (scalar _ (coeff C hp bound (trace.inv v z))) ≠ 0
    rwa [reduce_scalar]
  exact MixedTrace.Data.Input.of_silent trace (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r) (intoGroup C hp bound ι) (transition C hm a ν d prime) charts (sim C ν ha m)
    (fun g => congrArg (scalar _) (det g))
    (SwitchRing.unit hp switches_p_group C.char (C.residue_onto hm) (C.nilpotent hm))
    (odd hp large C.char)
    (fun x => ((QuotientKernel.vector (ι := Two) (surj (ι := ι) C hm)).kernel x).mp)
    _ _ nonzero s silent D v z hz

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.arithmetic_input
