import MRField.Release.ScoutMarkRule
import MRField.Release.ScoutDigitSite

/-!
# The unramified part of a change of character does not affect the score

The actual test character only has to agree with the stated multiple
of the single-prime character on inertia. This includes both orientations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5700
namespace MRScout.Mark
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {ψ : Hecke K} {n j : ℕ} [NeZero n]
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (odd : 2 < p) (m : Match (galCharacter y hy) ψ) (sur : Surjective y)
attribute [local instance] ECPoints.Global.Cyclic.reciprocity

def test (a b : G → ZMod p) (la : LC₁ (𝓝) a) (lb : LC₁ (𝓝) b)
    (ca : ∀ g t, a (g*t) = a g + a t) (cb : s1 χ b = 0) : cycles χ (𝓝) := by
  refine ⟨fun g t => a g * (χ g * b t),mem_cycles.mpr ⟨?_,?_⟩⟩
  · have l : LC₁ (𝓝) χ :=
      fun g => ((continuous_resK K ι).tendsto g).eventually (lc_tateLine K p (π g))
    intro g t
    refine ⟨_,(la g).and (l g),_,lb t,fun i hi j hj => ?_⟩
    change a i = a g ∧ χ i = χ g at hi
    change b j = b t at hj
    beta_reduce
    rw [hi.1,hi.2,hj]
  · funext g t u
    have he : b (t*u) = χ t * b u + b t := by
      have eq := congrFun (congrFun cb t) u
      rw [s1,Pi.zero_apply,Pi.zero_apply,sub_add_eq_add_sub,sub_eq_zero] at eq
      exact eq.symm
    simp only [Boundary.d₂,ca,he,map_mul,Pi.zero_apply]
    ring

theorem degree {a : G → ZMod p} (ca : ∀ g t, a (g*t) = a g + a t)
    (ia : ∀ g : G, g.val ∈ Arith.Local.inertia ℓ → a g = 0)
    {g t : G} (he : localDegree K ι g = localDegree K ι t) : a g = a t := by
  have e : (t⁻¹*g).val ∈ Arith.Local.inertia ℓ :=
    (localDegree_eq_one K ι).mp (by rw [map_mul,map_inv,he,inv_mul_cancel])
  calc a g = a (t*(t⁻¹*g)) := by rw [mul_inv_cancel_left]
    _ = a t := by rw [ca,ia _ e,add_zero]

theorem vanishes (w : cycles χ (𝓝))
    (hw : Factors₂ (localDegree K ι) w.val) : (C).cls w = 0 := by
  obtain ⟨l,d⟩ := mem_cycles.mp w.property
  obtain ⟨a,la,e⟩ := Site.vanishes K ι w.val l d hw
  exact ((C).cls_zero w).mpr (UnitLocal.primitive ι _ a la e)

theorem inertial (fix : ∀ g : G, tateLine K p (π g) = 1)
    (a c b : G → ZMod p) (ca : ∀ g t, a (g*t) = a g + a t)
    (cc : ∀ g t, c (g*t) = c g + c t) (cb : s1 χ b = 0)
    (ib : ∀ g : G, g.val ∈ Arith.Local.inertia ℓ → b g = 0)
    (r : ZMod p) (hi : ∀ g : G, g.val ∈ Arith.Local.inertia ℓ → a g = r*c g)
    (w v : cycles χ (𝓝))
    (hw : ∀ g t, w.val g t = a g * (tateLine K p (π g) * b t))
    (hv : ∀ g t, v.val g t = c g * (tateLine K p (π g) * b t)) :
    (C).cls w = r • (C).cls v := by
  have eb (g t : G) : b (g*t) = b g + b t := by
    have e := congrFun (congrFun cb g) t
    rw [s1,MonoidHom.comp_apply,fix,one_mul,Pi.zero_apply,Pi.zero_apply,
      sub_add_eq_add_sub,sub_eq_zero,add_comm] at e
    exact e.symm
  let u := fun g => a g - r*c g
  have eu (g t : G) : u (g*t) = u g + u t := by
    dsimp only [u]
    rw [ca,cc,mul_add]
    abel
  have iu (g : G) (hg : g.val ∈ Arith.Local.inertia ℓ) : u g = 0 := sub_eq_zero.mpr (hi g hg)
  rw [← map_smul,← sub_eq_zero,← map_sub]
  apply vanishes
  intro g g' t t' hg ht
  have e (i j : G) : (w - r • v).val i j = u i * b j := by
    change w.val i j - r * v.val i j = _
    rw [hw,hv,fix,one_mul,← mul_assoc,← sub_mul]
  rw [e,e,degree ι eu iu hg,degree ι eb ib ht]

end MRScout.Mark
#print axioms MRScout.Mark.test
#print axioms MRScout.Mark.inertial

