import Selmer.WeilTowerSite
import Selmer.WeilTowerLine
import Selmer.WeilTowerReduction
import Selmer.WeilTowerEuler
import Selmer.ArithDualLocal

/-!
# Ordinary places in the simultaneous geometric and mixed family

Use one special-fibre reduction and one sequence of geometric points.
A point test gives the positive lower bound. The ordinary upper bound
comes from the ambient residual Tate pairing. The coefficient line and
its constant extension need no separately supplied basis or comparison.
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

set_option maxHeartbeats 3600000 in
/-- Use the Euler characteristics of the residual representation and
the formal line, together with the residual H¹ Tate adjoint. Both the
comparison at all finite levels and the mixed chart use C itself. -/
def ordinary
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
    (diag : ∀ x ∈ (Q.base.pos v).u0,
      f.pair (embed (Switches ι p) x) (embed (Switches ι p) x) = 0)
    (plane : finrank k W = 2) (alt : ∀ w, f₀.pair w w = 0)
    (sim : ∀ g x y, f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y)
    (K : Conditions (χ₀.comp (A.loc v)) (O v))
    (inv : K.H2 →ₗ[k] k) (hi : Function.Injective inv)
    (dual : Function.Injective (localCup (G.action v) K (f := f₀) (fun g => sim (A.loc v g))))
    (ambient : finrank k (HAt A L₀ O v) = 2) (lineEuler : Euler (G.pos v)) :
    Site c B B₀ Q G red digits hm v 1 := by
  let X := (torsionSequence c B).restrict (A.loc v)
  let X₀ := P.residual c B B₀ digits hm
  let μ := Q.base.local_mul v
  have point := (P.division c B digits hm).point hp lat cyc
  have line := line_dimension C X₀ B₀.surj μ comp point plane nonzero
  have dim := C.positive_dimension X₀ B₀.surj f₀ plane nonzero alt μ comp point
    (χ₀.comp (A.loc v)) (fun g => sim (A.loc v g)) (K.extend inv) (K.extend_cob inv)
    (fun x test => local_radical (G.action v) K (fun g => sim (A.loc v g)) inv hi dual x
      (fun y => by rw [← K.extend_cls]; exact test y)) ambient
  have ok := (KummerPreimage.Ordinary.comparisons _ _ _
    (C.control X₀ B₀.surj μ X₀.divide ⟨1,(pow_one π).symm⟩)).1
  rw [res] at lineEuler
  obtain ⟨zero,erase⟩ := Euler.vanishing _ lineEuler ok (dim.trans line.symm)
  refine ⟨(P.data c digits).infinite,?_,
    (P.data c digits).divisible (Tower.Place.localLevel B (A.loc v)) X (P.v.identify c B) hm,
    ?_,?_⟩
  · rw [base]
    exact AtTower.ordinary P C comp hp lat cyc dim
  · let proj := redV.comp (embed (Switches ι p))
    have pow := reduction_power c B B₀ P digits hm proj square
    have gen := line_generator C X B.surj X₀ B₀.surj proj hm pow line
    have image := line_image C X B.surj X₀ B₀.surj proj hm pow
    rw [base] at diag
    rw [WeilLocal.constant_source Q v fixed,base,res]
    refine ordinary_chart (embed (Switches ι p)) (Wild.line X B.surj U')
      (scalar (Switches ι p))
      (fun r x => (mapVector (ι := I) (scalar (Switches ι p))).map_smulₛₗ r x)
      (MixedModel.localize red (A.loc v)) units gen (Wild.line X₀ B₀.surj U') image
      ker μ (Q.base.action v) (Q.source.action v) (G.action v)
      (fun g => embed_action (A.loc v g) (fixed g)) (C.line_stable X B.surj)
      (C.line_stable X₀ B₀.surj) diag (quotient_fixed C X₀ B₀.surj) ?_
    intro z lc hz closed
    obtain ⟨y,hy,e⟩ := erase z ⟨lc,hz⟩ closed
    exact ⟨y,hy.1,hy.2,e⟩
  · unfold positiveAt
    rw [res,zero,zero_add]
    exact ((Wild.projection_dimension _ ok).trans dim).symm.le

end Site
end Selmer.WeilTower

#print axioms Selmer.WeilTower.Site.ordinary
