import Bridge.PrimeColumnDescent

/-!
# Descent of full fibre data at a previous support
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Specialize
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

open Selmer.ContinuousFibre Selmer.Bar

variable (e : Embeddings) {s t : Set Nat.Primes} {M : Marks s} {L : Marks t}
  (i : s ⊆ t) {R W d : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  {α : GKS (supQ s) →* Module.End R W}
  {β : GKS (supQ t) →* Module.End R W}
  {F : Diagram (sites e L) β (𝓝) (fun _ => 𝓝)}
  (x : OldContinuous.Columns F d) (j : d)
  (act : β = α.comp (project i))
  (silent : ∀ v : t, v.val ∉ s → (F.pos v).u1 = ⊥)
  (G : Diagram (sites e M) α (𝓝) (fun _ => 𝓝))
  (retain : ∀ v : s, (F.pos (old i v)).u1 ≤ (G.pos v).u1)

def cochain : G.X :=
  ⟨⟨(factors e i x j act silent).choose,
    fun v a => x.localImage (old i v) a j,fun v => x.primitive (old i v) j⟩,
    (G.mem_X _).mpr ⟨(factors e i x j act silent).choose_spec.1,
      fun v => retain v (x.local_mem (old i v) j)⟩⟩

theorem pull (g : GKS (supQ t)) :
    (cochain e i x j act silent G retain).val.1 (project i g) = x.global g j :=
  (factors e i x j act silent).choose_spec.2 g

theorem cycle : G.differential₁ (cochain e i x j act silent G retain) = 0 := by
  let y := cochain e i x j act silent G retain
  have rel (v : s) (a : GQp v.val) :
      α (loc e s v.val a) = β (loc e t v.val a) := by rw [act]; rfl
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g h
    obtain ⟨a,rfl⟩ := (projection_quotient (includePlaces i)).surjective g
    obtain ⟨b,rfl⟩ := (projection_quotient (includePlaces i)).surjective h
    change α (project i a) (y.val.1 (project i b)) -
      y.val.1 (project i a * project i b) + y.val.1 (project i a) = 0
    have hp (k) : y.val.1 (project i k) = x.global k j := pull e i x j act silent G retain k
    rw [← map_mul,hp,hp,hp,x.global_mul]
    have ha : α (project i a) = β a := by rw [act]; rfl
    rw [ha]
    abel
  · funext v g h
    have hh := congrArg (fun z : RawFibre.Two (sites e L) W => z.2.1 (old i v) g h)
      (x.raw_closed j)
    change α (loc e s v.val g) (x.localImage (old i v) h j) -
      x.localImage (old i v) (g*h) j + x.localImage (old i v) g j = 0
    rw [rel]
    exact hh
  · funext v g
    change y.val.1 (project i (loc e t v.val g)) - x.localImage (old i v) g j -
      (α (loc e s v.val g) (x.primitive (old i v) j) - x.primitive (old i v) j) = 0
    have hp (k) : y.val.1 (project i k) = x.global k j := pull e i x j act silent G retain k
    rw [rel,hp]
    exact sub_eq_zero.mpr (x.rel (old i v) g j)

def descend : OldContinuous.Columns G d where
  col j := cochain e i x j act silent G retain
  closed j := cycle e i x j act silent G retain

theorem descend_global (g : GKS (supQ t)) :
    (descend e i x act silent G retain).global (project i g) j = x.global g j :=
  pull e i x j act silent G retain g

end ECPoints.Global.Prime.Excision.Specialize
#print axioms ECPoints.Global.Prime.Excision.Specialize.cycle
#print axioms ECPoints.Global.Prime.Excision.Specialize.descend_global
