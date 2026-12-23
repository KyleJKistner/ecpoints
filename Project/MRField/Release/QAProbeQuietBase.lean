import MRField.Release.QAProbeScaled

/-! Inertia at an unchanged option, including the anchor in the omitted
direction. All switches are trivial there. The remaining scalar rotation
disappears only after reduction, even on a changed lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace Panel
variable (F) (j : Fin l) (ht : t ≤ m) (sign : Bool)
    {q : Nat.Primes} (ρ : qbar →+* Qpbar q) {g : GK (Arch.number k)}
    {i : Fin l}

theorem same_at_place (u v : F.Vertex) (eq : u i = v i)
    (at_u : finPlace (Arch.number k) ρ = F.prime (u i))
    (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    F.χ u ((Arch.group k).symm g) = F.χ v ((Arch.group k).symm g) := by
  have he : finPlace (Arch.number k) ρ ∉ Cond.ram (Arch.idele k (F.χ u / F.χ v)) := by
    apply Ray.silent.mp
    rw [at_u,map_div,map_div,reading_at,eq,reading_at,div_self']
  have e := character_at_inertia _ ρ he hg
  rw [Char.div_apply] at e
  exact (div_eq_one_iff_eq ((F.χ v).ne_zero _)).mp e

theorem slope_fixed (u v : F.Vertex) (at_u : finPlace (Arch.number k) ρ = F.prime (u i))
    (hg : g ∈ inertiaAt (Arch.number k) ρ) (a : Fin l) (ha : i ≠ a) :
    slopeAt F j ht sign u v g a = 0 := by
  have eq : u i = face F u v {a} i := by simp [face,ha]
  have h := signed_eq sign (layer_order F j ht u) (layer_order F j ht (face F u v {a}))
    _ (same_at_place F ρ _ _ eq at_u hg)
  have he : turnAt F j ht sign u ((Arch.group k).symm g) =
      turnAt F j ht sign (face F u v {a}) ((Arch.group k).symm g) := congrArg Inv.inv h
  rw [slopeAt,ratio,MonoidHom.div_apply,he,div_self',digit_one]

end Panel

namespace Side.Scale.Along
variable {V : Type} [AddCommGroup V] {j : Fin l} {B : Finset (Fin l)}
    {X : Side (GK (Arch.number k)) (Coeff.pi p t) p j B V} {L : X.Scale A}
    {ht : t ≤ m} {sign : Bool} {shift : Trace A p t} {u v : F.Vertex}
    {R : Digit p t (MRField.Geom A) V}
    (H : L.Along F ht sign shift u v R)

include H in
theorem residual_quiet (g : GK (Arch.number k))
    (good : QAInterp.Quiet A p ((Arch.group k).symm g)) (y : X.box.U) :
    X.box.red (X.box.base g y) = X.box.red y := by
  let a := turnAt F j ht sign u ((Arch.group k).symm g)
  have e : ∀ x, X.box.base g (L.f x) = scalar p t a • L.f x := by
    intro x
    rw [H.action,original,LinearMap.smul_apply,quiet_rep A _ good,map_smul]
  rw [L.transfer e,map_smul,← QAInterp.digit_eq,add_smul,one_smul,mul_smul,X.box.killed,add_zero]

include H in
theorem idle {i : Fin l} (hi : i ∉ B) (hs : badPlaces A p ⊆ s.S)
    {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (at_u : finPlace (Arch.number k) ρ = F.prime (u i))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) (x : X.M) :
    g • x = x := by
  have quiet := good_outside A p hs (F.outside (u i)) q ρ at_u g hg
  have he (a : Fin l) (ha : a ∈ B) : X.box.scalar (X.box.a g a) =
      if a = j then ((0 : ℤ) : ZMod p) else 0 := by
    rw [H.switches g a ha,slope_fixed F j ht sign ρ u v at_u hg a (fun e => hi (e ▸ ha))]
    simp
  apply sub_eq_zero.mp
  apply X.box.unique
  intro I hI
  rw [Box.one_shift X.box X.sur g (H.residual_quiet g quiet) j 0 he x hI]
  simp

end Side.Scale.Along
end QAProbe
#print axioms QAProbe.Panel.same_at_place
#print axioms QAProbe.Panel.slope_fixed
#print axioms QAProbe.Side.Scale.Along.residual_quiet
#print axioms QAProbe.Side.Scale.Along.idle
