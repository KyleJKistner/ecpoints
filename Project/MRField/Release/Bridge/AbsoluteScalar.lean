import MRField.Release.Bridge.CentralCocycle
import MRField.Release.Bridge.ScalarSplitting

/-!
# Absolute local detection in degree two

The coefficient may be any continuous one-dimensional prime-field
character at an odd prime. There is no hypothesis on a class group, on
roots of unity in the field, on normalization, or on the set of bad
places. The local conditions range over every finite embedding.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer Selmer.Bar Selmer.Primitive Filter Topology

variable {F : IntermediateField ℚ ℂ} [NumberField F] {p : ℕ} [Fact p.Prime]
  {ψ : GK F →* ZMod p} {z : GK F → GK F → ZMod p}

/-- All finite embeddings have a continuous primitive. -/
def FiniteSplits (ψ : GK F →* ZMod p) (z : GK F → GK F → ZMod p) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
    ∃ b : localGal F ι → ZMod p, LC₁ (𝓝) b ∧
      s1 (ψ.comp (resK F ι)) b = fun g h => z (resK F ι g) (resK F ι h)

theorem absolute_scalar (odd : 2 < p) (hψ : LC₁ (𝓝) ψ)
    (hz : LC₂ (𝓝) z) (hd : s2 ψ z = 0) (loc : FiniteSplits ψ z) :
    ∃ b : GK F → ZMod p, LC₁ (𝓝) b ∧ s1 ψ b = z := by
  obtain ⟨K,hK,eq⟩ := split_field ψ hψ
  let i := Subgroup.inclusion (Split.le ψ eq)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let y := fun g h => z (i g) (i h)
  have hy : LC₂ (𝓝) y := lc₂_of_continuous hz ci
  have hi (g : GK K) : ψ (i g) = 1 := Split.coeff ψ eq g
  have dy : d2 (1 : GK K →* Module.End (ZMod p) (ZMod p)) y = 0 := by
    funext g h j
    have hh := congrFun (congrFun (congrFun hd (i g)) (i h)) (i j)
    simp only [s2,Boundary.d₂,hi,one_mul,Pi.zero_apply] at hh
    simp only [d2,y,map_mul,Pi.zero_apply]
    exact hh
  have ll (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
      ∃ b : localGal K ι → ZMod p, LC₁ (𝓝) b ∧
        ∀ g h, b h - b (g*h) + b g = y (resK K ι g) (resK K ι h) := by
    let j := Subgroup.inclusion (local_le (Split.le ψ eq) ι)
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    obtain ⟨b,hb,he⟩ := loc ℓ ι
    refine ⟨b ∘ j,fun g => (cj.tendsto g).eventually (hb (j g)),fun g h => ?_⟩
    have ht := congrFun (congrFun he (j g)) (j h)
    have ha : ψ (resK F ι (j g)) = 1 := hi (resK K ι g)
    rw [s1,MonoidHom.comp_apply,ha,one_mul,← map_mul] at ht
    exact ht
  obtain ⟨b,hb,hb'⟩ := absolute_trivial (p := p) Fact.out (Split.imag ψ eq)
    (Split.mu ψ eq) hy dy ll
  let t := Split.toField ψ eq
  have ct := Split.continuous_toField ψ eq
  refine transfer_prime_to (splitMap ψ) (split_lc ψ hψ) (split_order odd)
    hz hd (b := b ∘ t) (fun x => (ct.tendsto x).eventually (hb (t x))) ?_
  funext g h
  have hg : ψ g.val = 1 := hi (t g)
  simp only [s1,MonoidHom.comp_apply,Subgroup.coe_subtype,hg,one_mul,Function.comp_apply,map_mul]
  exact congrFun (congrFun hb' (t g)) (t h)

end ECPoints.Global

#print axioms ECPoints.Global.absolute_scalar
