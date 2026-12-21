import Bridge.PrimeExcisionSites

/-!
# The representation diagram on the intermediate support

Extend the original positive complexes by zero. The required
Frobenius bijectivity is checked in the smaller global quotient.
Inflation only uses comparison of the retained local terms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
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
variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
  {μ : GKS (supQ s) →* Module.End E V}
  (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  {ν : GKS (supQ t) →* Module.End E V}
  (H : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝))

def positive (t : Set Nat.Primes) :
    ∀ v, Positive (μ.comp ((middle e M t).loc v)) (O e s t v)
  | Sum.inl q => G.pos q
  | Sum.inr _ => Positive.silent _ _

def intermediate (t : Set Nat.Primes) :
    Diagram (middle e M t) μ (𝓝) (O e s t) where
  mul := G.mul
  local_mul _ := mul_nhds
  loc := loc_cont e M
  act := G.act
  pos := positive e M G t

def Invert (s t : Set Nat.Primes) (μ : GKS (supQ s) →* Module.End E V) : Prop :=
  ∀ q ∈ t, q ∉ s →
    Bijective ((μ (loc e s q (North.frob q)) - LinearMap.id) : Module.End E V)

theorem loc_frob (q : Nat.Primes) (s : Set Nat.Primes) :
    unramLoc e q s arith = loc e s q (North.frob q) :=
  congrArg (loc e s q) (lift_arith q)

def added (inv : Invert e s t μ) :
    (retain M t).Added (intermediate e M G t) G where
  old _ := rfl
  zero v hv := by
    rcases v with v | q
    · exact (hv ⟨v,rfl⟩).elim
    · exact ⟨rfl,rfl⟩
  pro := added_pro e M
  sep := added_sep e M
  invert v hv := by
    rcases v with v | q
    · exact (hv ⟨v,rfl⟩).elim
    · change Bijective ((μ (unramLoc e q.val s arith) - LinearMap.id) : Module.End E V)
      rw [loc_frob]
      exact inv q.val q.property.1 q.property.2


/-- The terms needed for the middle two maps of the excision span. -/
def Retains : Prop :=
  ∀ v : s, (G.pos v).u1 ≤ (H.pos (old i v)).u1 ∧ (G.pos v).u2 ≤ (H.pos (old i v)).u2

private def MapsAt (v : t) (r : Route e i v) : Prop :=
  (∀ x ∈ ((intermediate e M G t).pos r.place).u1,
    (fun g => x (r.localMap g)) ∈ (H.pos v).u1) ∧
  (∀ z ∈ ((intermediate e M G t).pos r.place).u2,
    (fun g h => z (r.localMap g) (r.localMap h)) ∈ (H.pos v).u2)

private theorem mapsAt (kept : Retains e M L i G H) (v : t) :
    MapsAt e M L i G H v (route e i v) := by
  by_cases hv : v.val ∈ s
  · rw [route,dite_eq_left hv]
    exact ⟨fun _ hx => (kept ⟨v.val,hv⟩).1 hx,fun _ hz => (kept ⟨v.val,hv⟩).2 hz⟩
  rw [route,dite_eq_right hv]
  constructor
  · intro x hx
    have ex : x = 0 := (Submodule.mem_bot E).mp hx
    subst x
    exact (H.pos v).u1.zero_mem
  · intro z hz
    have ez : z = 0 := (Submodule.mem_bot E).mp hz
    subst z
    exact (H.pos v).u2.zero_mem

theorem fits (act : ∀ g, ν g = μ (project i g)) (kept : Retains e M L i G H) :
    (arrow e M L i).Fits (intermediate e M G t) H :=
  ⟨arrow_cont e M L i,act,fun v => (mapsAt e M L i G H kept v).1,
    fun v => (mapsAt e M L i G H kept v).2⟩

/-- The common case of equal old positive images. No hypothesis on
the large diagram at the new sites occurs in this map. -/
theorem fits_of_eq (act : ∀ g, ν g = μ (project i g))
    (first : ∀ v, (G.pos v).u1 = (H.pos (old i v)).u1)
    (second : ∀ v, (G.pos v).u2 = (H.pos (old i v)).u2) :
    (arrow e M L i).Fits (intermediate e M G t) H :=
  fits e M L i G H act (fun v => ⟨(first v).le,(second v).le⟩)

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.added
#print axioms ECPoints.Global.Prime.Excision.fits
#print axioms ECPoints.Global.Prime.Excision.fits_of_eq
