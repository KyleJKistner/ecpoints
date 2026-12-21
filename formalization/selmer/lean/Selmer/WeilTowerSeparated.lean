import Selmer.WeilTowerOrdinary
import Selmer.WeilTowerDiagonal

/-!
# Ordinary local control from separated residual characters

The coefficient pairing on the ordinary line is a consequence of the
similitude relation over the group algebra and the residual separation.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage
open SwitchRing Boundary Normalize ResidualRows KummerPreimage.Tower Module
open ArithDual ScalarRealization

variable {R k Γ S W I ι : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k]
  [Group Γ] [AddCommGroup W] [Module k W] [Finite W] [Nontrivial W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι p)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι p)) →+ W}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {J U E : Type} [CommRing J] [AddCommGroup U] [Module J U] [AddCommGroup E]
  {π : J} {m : ℕ} {Jact : Γ →* Module.End J U} {geom : Γ →* AddMonoid.End E}
  {Z : Tower π Jact N geom} {c : Z.Compatible}
  {B : Level π m Jact (specialized a ν 1)} {B₀ : Level π 1 Jact L₀}
  {digits : Digits π} {hm : 0 < m}

namespace Site
variable (c B B₀ Q G red digits hm) [TrivialStar k]

set_option maxHeartbeats 2400000 in
def separated
    (square : ∀ t, redV (embed (Switches ι p) (B.p t)) = B₀.p t)
    (units : ∀ r, red.ρ r ≠ 0 → IsUnit r)
    (ker : ∀ x, redV x = 0 → x ∈ RingHom.ker red.ρ •
      (⊤ : Submodule (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))))
    (v : S) (fixed : ∀ g, ν (A.loc v g) = 1)
    (P : LocalPoints Z (A.loc v) (O v))
    {D : Type} [AddCommGroup D] {H : Subgroup (A.D v)} [H.Normal]
    {U' : Submodule J (primaryGroup c)}
    (C : Wild.Reduction (P.division c B digits hm) H D U')
    (comp : Wild.Compact (O v)) (hp : Irreducible p)
    (lat : Wild.LatticeAt p (rational P.U)) (cyc : (P.v.localTower.φ + 1) ^ p = 1)
    (nonzero : ∃ y, C.σ y = 0 ∧ y ≠ 0)
    (base : Q.base.pos v = C.positive ((torsionSequence c B).restrict (A.loc v))
      B.surj (Q.base.local_mul v))
    (res : G.pos v = C.positive (P.residual c B B₀ digits hm) B₀.surj (Q.base.local_mul v))
    (starred : ∀ r, red.ρ (star r) = red.ρ r)
    (lift : ∀ g x y, f.pair (universal a ν g x) (universal a ν g y) = χ g * f.pair x y)
    (sep : Separated (L₀.comp (A.loc v)) (χ₀.comp (A.loc v)))
    (plane : finrank k W = 2) (alt : ∀ w, f₀.pair w w = 0)
    (sim : ∀ g x y, f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y)
    (K : Conditions (χ₀.comp (A.loc v)) (O v))
    (inv : K.H2 →ₗ[k] k) (hi : Function.Injective inv)
    (dual : Function.Injective (localCup (G.action v) K (f := f₀) (fun g => sim (A.loc v g))))
    (ambient : finrank k (HAt A L₀ O v) = 2) (lineEuler : Euler (G.pos v)) :
    Site c B B₀ Q G red digits hm v 1 := by
  refine ordinary Q G red c B B₀ digits hm square units ker v fixed P C comp hp lat cyc nonzero
    base res ?_ plane alt sim K inv hi dual ambient lineEuler
  let X := (torsionSequence c B).restrict (A.loc v)
  let X₀ := P.residual c B B₀ digits hm
  let proj := redV.comp (embed (Switches ι p))
  have point := (P.division c B digits hm).point hp lat cyc
  have line := line_dimension C X₀ B₀.surj (Q.base.local_mul v) comp point plane nonzero
  have pow := reduction_power c B B₀ P digits hm proj square
  have gen := line_generator C X B.surj X₀ B₀.surj proj hm pow line
  rw [base]
  exact diagonal (embed (Switches ι p)) (Wild.line X B.surj U')
    (scalar (Switches ι p))
    (fun r x => (mapVector (ι := I) (scalar (Switches ι p))).map_smulₛₗ r x)
    (MixedModel.localize red (A.loc v)) units starred gen
    (fun g => lift (A.loc v g))
    (fun g => embed_action (A.loc v g) (fixed g)) (C.line_stable X B.surj) sep

end Site
end Selmer.WeilTower

#print axioms Selmer.WeilTower.Site.separated
