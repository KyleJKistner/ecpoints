import Bridge.PrimeExcisionEndpoint
import Bridge.PrimeOldOrigin

/-!
# Excision directly from the small jet charts

All target data on the enlarged support are built internally. Retain
the actual residual chart of the source and use silent charts at the
omitted primes. The scalar of the source need not be supplied in the
same presentation as the cyclotomic character of the smaller support.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite


variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s t : Set Nat.Primes} [Fintype s] [Fintype t] (i : s ⊆ t)
  (M : Marks s) (L : Marks t) (hp : p ∈ s) (odd : 2 < p.val)
  (quiet : ∀ q ∈ t, q ∉ s → Quiet E p q)
  {B R V X ι Γ : Type*} [Group Γ] [CommRing B] [StarRing B] [Finite B]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R] [Finite R] [FiniteDimensional (ZMod p) R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  [AddCommGroup V] [Module R V] [Finite V]
  [Module.Free R[ε] (Jet.V R V)] [Module.Finite R[ε] (Jet.V R V)]
  [AddCommGroup X] [Module B X] [Fintype ι] [DecidableEq ι]
  {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {κ : GKS (supQ t) →* Module.End B X}
  {π : GKS (supQ s) →* Γ}
  {f : Translation.Form R V} {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {fs : Translation.Form B X}
  {ξ : GKS (supQ s) →* ZMod p} {ξ' : GKS (supQ t) →* ZMod p} {ω : GKS (supQ t) →* B}
  {c : Cochain f Γ ι} (red : JetReduction c π f₀ μ) (dir : Direction Γ R)
  {K : Diagram (sites point M) ((Jet.L c dir).comp π) (𝓝) (fun _ => 𝓝)}
  {G : Diagram (sites point L) ν (𝓝) (fun _ => 𝓝)}
  {H : Diagram (sites point L) κ (𝓝) (fun _ => 𝓝)}
  {q : X →+ Leaf p}
  {ρ : Chart.Transition q fs ω f₀ ξ' κ ν}
  {source : Chart.Family q (RingHom.ker ρ.ρ) fs ω f₀ ξ' H G}
  (v : t) (n : ℕ) {hn : 0 < p.val ^ (n+1)} {φ : ZMod (p.val ^ (n+1)) →+* B}
  (D : (Prime.normalized (i hp) point L odd v n).Input hn φ ρ source)
  {b : Basis ι (ZMod p) (GlobalSelmer G)} {A : Matrix ι ι B}
  {θ : B →+* R[ε]} {a : X →+ Jet.V R V}
  (src : D.model.Realizes b A)
  (atPrime : ∀ q : Nat.Primes, ν.comp (loc point t q) = localRep E p q)
  (act : ν = μ.comp (project i))
  (ch : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (ξ g))
  (nd : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom) (Jet.form f)
    ((Jet.chi c).comp π) f₀ ξ K (restrict point M L i G act))
  (sm : ∀ r x, a (r • x) = θ r • a x)
  (equiv : ∀ g x, a (κ g x) = Jet.L c dir (π (project i g)) (a x))
  (one : ∀ v : s, ∀ x ∈ (H.pos (old i v)).u1, (fun g => a (x g)) ∈ (K.pos v).u1)
  (two : ∀ v : s, ∀ z ∈ (H.pos (old i v)).u2, (fun g h => a (z g h)) ∈ (K.pos v).u2)
  (sq : ∀ x, red.jet (a x) = q x)
  (silent : ∀ v : t, v.val ∉ s → (H.pos v).u1 = ⊥ ∧ (H.pos v).u2 = ⊥)
  (onNew : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _)

include ch in
omit [Fintype s] [Fintype t] [Finite R] [FiniteDimensional (ZMod p) R] [StarRing (ZMod p)]
  [TrivialStar (ZMod p)] [Finite V] [Module.Free R[ε] (Jet.V R V)]
  [Module.Finite R[ε] (Jet.V R V)] [Fintype ι] [DecidableEq ι] in
theorem jet_multiplier : ((Jet.chi c).comp π).comp (project i) =
    twist R[ε] (ξ.comp (project i)) := by
  ext g
  · exact ch _
  · rfl

include quiet src atPrime ch nd charts sm equiv one two sq silent onNew in
theorem jet_endpoint
    (eq : ξ = character hp)
    {x : ι → GKS (supQ s) → Jet.V R V} {Z : Matrix ι ι R}
    (marked : letI := JetRing.maximal_alg red.ρ
      ActionSwitch.Endpoint K (Jet.form f) (shift point M (normalized point M hp odd) eq)
        (JetRing.m red.ρ.toRingHom) x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = red.jet ∘ (x j ∘ project i) ∧ classOfGlobal G z = b j)
    {d : ℕ} (nil : RingHom.ker red.ρ.toRingHom ^ (d+1) = ⊥)
    (high : ∀ j l, Z j l ∈ RingHom.ker red.ρ.toRingHom ^ d) :
    A.map θ = Pairing.deform 0 Z := by
  have et : ξ' = ξ.comp (project i) := (actual_character point L (i hp) odd v n D).trans
    ((project_char i hp).symm.trans (congrArg (fun u => MonoidHom.comp u (project i)) eq.symm))
  subst ξ' ν
  let := JetRing.maximal_alg red.ρ
  let : Finite (Jet.V R V) := Finite.of_injective
    (fun x : Jet.V R V => (Jet.fst x, Jet.snd x))
    (fun _ _ h => Jet.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have fixed (w : t) (hw : w.val ∉ s) (u : Leaf p)
      (hu : ∀ g, μ (loc point s w.val g) u = u) : u = 0 := by
    apply (quiet w.val w.property hw).fixed
    rw [← atPrime]
    exact hu _
  let R₀ := Chart.Transition.jet red dir (project i) nd ch
  let C := inflate_charts point M L i K _ G charts (restrict_pull point M L i G) onNew fixed
  have change := inflate_change point M L i K H θ a sm equiv one two silent
  have ann : ∀ r ∈ JetRing.m red.ρ.toRingHom, ∀ j l, r.fst * Z j l = 0 := by
    intro r hr j l
    have h := Ideal.mul_mem_mul ((JetRing.mem _ _).mp hr) (high j l)
    rw [← pow_succ',nil] at h
    exact Ideal.mem_bot.mp h
  exact endpoint E p i M L hp odd quiet v n D R₀ C src change sq atPrime
    (inflate_retains point M L i K) eq (jet_multiplier p i ch)
    (JetRing.nilpotent nil) (red.jet_kernel (m := JetRing.m red.ρ.toRingHom) (JetRing.nilpotent nil)) marked reps ann

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.jet_multiplier
#print axioms ECPoints.Global.Prime.Excision.jet_endpoint
