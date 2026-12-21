import Selmer.FrameInput
/-!
# The simultaneous theorem in an integral rank-two frame

The residual vector is a coordinate column. The quotient, trace scalar
map, involution, finite levels and divisible action are determined here.
The input includes the geometric places, compatible local charts, residual
arithmetic duality and the ordinary mixed scalar trace.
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

open Duality ResidualRows
variable {a d} (hp : Irreducible p) {r : ℕ} (bound : m ≤ (p-1)*r) (ha : HasDet a d)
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

variable {E : Type} [AddCommGroup E] {geom : Γ →* AddMonoid.End E}
  {W : KummerPreimage.Tower C.π (integral a) N geom} (c : W.Compatible)
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  (P : GeometricPlaces c (atLevel C a ν m) (atResidue C a) Q (C.digits prime) hm)
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained A O q M)

set_option maxHeartbeats 3200000 in
def Simultaneous : Prop :=
  ∃ data : trace.Input (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r)
      (intoGroup C hp bound ι) (transition C hm a ν d prime) charts,
  ∃ Δ : Matrix t t (B C m ι),
    data.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map (ρ C hm ι) = 0 ∧
    ∀ e : ι → Fin p,
      (∀ i : ι, specialize (C.reduced_root m) e (generator (C.R m) p i) =
        C.fJ m C.u ^ (e i).val) ∧
      (C.residue hm).comp (specialize (C.reduced_root m) e) = ρ C hm ι ∧
      Nonempty (Kernel (Δ.map (specialize (C.reduced_root m) e)) ≃ₗ[C.R m]
        FibreSubgroup.Sel (Q.fibre (character (C.reduced_root m) e))) ∧
      (letI : Module J (Coker (Δ.map (specialize (C.reduced_root m) e))) :=
          Module.compHom (Coker (Δ.map (specialize (C.reduced_root m) e))) (C.fJ m)
       Nonempty (Coker (Δ.map (specialize (C.reduced_root m) e)) ≃ₗ[J] ModScalar
         (StarDual (sites.subgroup
           ((geometricLayers c (atLevel C a ν m) (atResidue C a)).twisted (character C.root e))
           inertia
           ((P.baseline (red := transition C hm a ν d prime) c (atLevel C a ν m)
             (atResidue C a) charts).places (character C.root e))) (Pruefer p)) (C.π ^ m)))

set_option maxHeartbeats 5000000 in
theorem family (cover : AllPlaces.Cover q N M inertia)
    (large : 2 < p) (det : ∀ g, coeff C hp bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (D : ArithDual.Cohomology G (small_sim C hm ν prime ha) H K I)
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (nz : C.residue hm (coeff C hp bound (trace.inv v z)) ≠ 0) :
    (2 ≤ m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    Simultaneous (inertia := inertia) C hm ν prime hp bound trace charts c P b sites := by
  let data := arithmetic_input C hm ν prime hp bound ha trace charts large det s silent D v z nz
  refine ⟨fun h => C.specialize_injective hp h, data, ?_⟩
  exact geometric_family c (atLevel C a ν m) (atResidue C a) data b cover sites
    (C.residue hm) rfl hp C.char (C.chain m) (C.starf m) C.root C.unitary rfl P

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.family
