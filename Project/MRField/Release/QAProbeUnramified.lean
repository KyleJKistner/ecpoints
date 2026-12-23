import MRField.Release.QAProbeContinuity
import MRField.Release.QAProbeQuietBase
import MRField.Release.QAInterpMarkOrder
import MRField.MarkChange

/-! Applying the supplied §5 ReadsP result to the full old polynomial
cocycle. The action is trivial on inertia at each unchanged direction,
so the zero subgroup satisfies the required p-power criterion. -/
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

namespace Side.Scale.Along
variable {V : Type} [AddCommGroup V] {j : Fin l} {B : Finset (Fin l)}
    {X : Side (GK (Arch.number k)) (Coeff.pi p t) p j B V} {L : X.Scale A}
    {ht : t ≤ m} {sign : Bool} {shift : Trace A p t} {u v : F.Vertex}
    {R : Digit p t (MRField.Geom A) V}
    (H : L.Along F ht sign shift u v R)

def representation (H : L.Along F ht sign shift u v R) :
    DiscreteAction (SAV.GK k) X.M where
  act := {
    toFun := fun g => AddMonoidHom.mk' (fun x => Arch.group k g • x) (smul_add _)
    map_one' := AddMonoidHom.ext fun x => by
      change Arch.group k 1 • x = x
      rw [map_one,one_smul]
    map_mul' := fun g h => AddMonoidHom.ext fun x => by
      change Arch.group k (g*h) • x = Arch.group k g • (Arch.group k h • x)
      rw [map_mul,mul_smul] }
  lc x := (H.action_lc x).comp_continuous (Arch.continuous_group k)

theorem crossed :
    H.representation.crossed (fun g => X.cochain (Arch.group k g)) := by
  refine ⟨H.cochain_lc.comp_continuous (Arch.continuous_group k),?_⟩
  intro g h
  simp only [map_mul]
  exact MRChecks.Expansion.crossed X.box _ _

variable {i : Fin l} (hi : i ∉ B) (hs : badPlaces A p ⊆ s.S)
    {D : Marks k} (read : ReadsP p D (F.prime (u i)))
    (zero : X.cochain (Arch.group k (D.τ (F.prime (u i)))) = 0)

include hi hs in
theorem fixed_region {q : Nat.Primes} (ρ : qbar →+* Qpbar q.val)
    (eq : finPlace (Arch.number k) ρ = F.prime (u i))
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion ρ k) (x : X.M) :
    H.representation.act g x = x := by
  obtain ⟨y,hy,rfl⟩ := hg
  change Arch.group k ((Arch.group k).symm y) • x = x
  rw [MulEquiv.apply_symm_apply]
  exact H.idle hi hs ρ eq hy x

include H hi hs read zero in
theorem vanishes_at_placement {q : Nat.Primes} (ρ : qbar →+* Qpbar q.val)
    (eq : finPlace (Arch.number k) ρ = F.prime (u i))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    X.cochain g = 0 := by
  let w := F.prime (u i)
  have hz := H.crossed
  have at_mark : Ambient.inertiaRegion (D.emb w) k ≤ QAInterp.zeroGroup hz := by
    apply read _ (QAInterp.open_zeroGroup hz) _ zero
    intro t ht
    have e := QAInterp.crossed_pow hz
      (fun x => H.fixed_region hi hs (D.emb w) (D.above w) t ht _) p
    change X.cochain (Arch.group k (t^p)) = 0
    exact e.trans (by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul])
  obtain ⟨a,ha⟩ := Ambient.conjugator (k := k) ⟨q,ρ⟩ ⟨w.resPrime,D.emb w⟩
    (eq.trans (D.above w).symm)
  let t := (Arch.group k).symm g
  have ht : t ∈ Ambient.inertiaRegion ρ k := ⟨g,hg,rfl⟩
  have e : X.cochain (Arch.group k t) = 0 :=
    Ambient.conjugate_zero (r := H.representation)
      (w := fun y => X.cochain (Arch.group k y)) hz
      (σ := a) (t := t) (at_mark (ha t ht)) (H.fixed_region hi hs ρ eq t ht _)
  simpa only [t,MulEquiv.apply_symm_apply] using e

end Side.Scale.Along
end QAProbe
#print axioms QAProbe.Side.Scale.Along.representation
#print axioms QAProbe.Side.Scale.Along.crossed
#print axioms QAProbe.Side.Scale.Along.fixed_region
#print axioms QAProbe.Side.Scale.Along.vanishes_at_placement
