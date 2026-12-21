import Bridge.PrimeUnramified

/-!
# Intermediate sites in the omission and inflation of silent primes

Keep literal local groups on the smaller support. Each newly added
prime first contributes only the unramified group, with localization
through the smaller global quotient. The subsequent map from the
larger support is the identity on each retained local group and the
absolute degree at each new prime.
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

abbrev Index (s t : Set Nat.Primes) := s ⊕ (t \ s : Set Nat.Primes)

structure Site (s : Set Nat.Primes) where
  D : Type
  [grp : Group D]
  [top : TopologicalSpace D]
  [cont : IsTopologicalGroup D]
  [sep : T2Space D]
  loc : D →* GKS (supQ s)
  continuous : Continuous loc
  fr : D
  inertia : Subgroup D

attribute [local instance] Site.grp Site.top Site.cont Site.sep

variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t)

def single : Index s t → Site s
  | Sum.inl q =>
    { D := GQp q.val
      loc := Prime.loc e s q.val
      continuous := continuous_loc e s q.val
      fr := North.frob q.val
      inertia := North.inertia q.val }
  | Sum.inr q =>
    { D := Unram
      loc := unramLoc e q.val s
      continuous := continuous_unramLoc e q.val
      fr := arith
      inertia := ⊥ }

abbrev middle (t : Set Nat.Primes) : Sites (GKS (supQ s)) (Index s t) where
  D v := (single e v).D
  grp v := (single e v).grp
  loc v := (single e v).loc
  fr v := (single e v).fr
  inertia v := (single e v).inertia
  q₀ := Sum.inl M.q₀
  q₁ := Sum.inl M.q₁
  distinct h := M.distinct (Sum.inl.inj h)

abbrev retain (t : Set Nat.Primes) : Retain (Index s t) s where
  i := ⟨Sum.inl,Sum.inl_injective⟩
  q₀ := M.q₀
  q₁ := M.q₁
  distinct := M.distinct

abbrev O (s t : Set Nat.Primes) (v : Index s t) : (single e v).D → Filter (single e v).D := 𝓝

theorem old_sites : (retain M t).old (middle e M t) = sites e M := rfl

theorem added_procyclic (v : Index s t) (hv : v ∉ Set.range (retain M t).i) :
    Nonempty (Selmer.ExcisionTrace.Procyclic (O e s t v)) := by
  rcases v with v | q
  · exact (hv ⟨v,rfl⟩).elim
  · exact ⟨procyclic⟩

def added_pro (v : Index s t) (hv : v ∉ Set.range (retain M t).i) :
    Selmer.ExcisionTrace.Procyclic (O e s t v) :=
  (added_procyclic e M v hv).some

theorem added_sep (v : Index s t) (_hv : v ∉ Set.range (retain M t).i)
    (x y : (single e v).D) (hne : x ≠ y) :
    ∃ U ∈ O e s t v x, ∃ V ∈ O e s t v y, Disjoint U V := by
  obtain ⟨U,V,hU,hV,hx,hy,dis⟩ := t2_separation hne
  exact ⟨U,hU.mem_nhds hx,V,hV.mem_nhds hy,dis⟩

structure Route (e : Embeddings) {s t : Set Nat.Primes} (i : s ⊆ t) (v : t) where
  place : Index s t
  localMap : GQp v.val →* (single e place).D
  cont : Continuous localMap
  square : ∀ g, project i (loc e t v.val g) = (single e place).loc (localMap g)

def viaOld (v : t) (h : v.val ∈ s) : Route e i v where
  place := Sum.inl ⟨v.val,h⟩
  localMap := MonoidHom.id _
  cont := continuous_id
  square _ := rfl

def viaDegree (v : t) (h : v.val ∉ s) : Route e i v where
  place := Sum.inr ⟨v.val,v.property,h⟩
  localMap := (Curve.northDegree _).d
  cont := (Curve.northDegree _).cont
  square g := (factor e v.val h g).symm

def route (v : t) : Route e i v :=
  if h : v.val ∈ s then viaOld e i v h else viaDegree e i v h

lemma route_retained (v : s) :
    route e i (old i v) = viaOld e i (old i v) v.property :=
  dite_eq_left v.property

lemma route_new (v : t) (hv : v ∉ Set.range (old i)) :
    route e i v = viaDegree e i v (outside i v hv) :=
  dite_eq_right (outside i v hv)

abbrev arrow : Arrow (middle e M t) (sites e L) where
  φ := project i
  j v := (route e i v).place
  r v := (route e i v).localMap
  square v := (route e i v).square

theorem arrow_cont : (arrow e M L i).Continuous (𝓝) (O e s t) (𝓝) (fun _ => 𝓝) :=
  ⟨fun _ => (projection_quotient (includePlaces i)).continuous.continuousAt,
   fun v _ => (route e i v).cont.continuousAt⟩

theorem extra (v : t) (hv : v ∉ Set.range (old i)) :
    (arrow e M L i).j v ∉ Set.range (retain M t).i := by
  change (route e i v).place ∉ _
  rw [route_new e i v hv]
  rintro ⟨w,hw⟩
  exact Sum.inl_ne_inr hw

lemma loc_cont (v : Index s t) :
    ∀ g, Tendsto ((middle e M t).loc v) (O e s t v g) (𝓝 ((middle e M t).loc v g)) :=
  fun _ => (single e v).continuous.continuousAt

lemma scalar {p : Nat.Primes} (hp : p ∈ s) (v : Index s t) :
    Conditions ((character hp).comp ((middle e M t).loc v)) (O e s t v) :=
  ⟨mul_nhds,fun g => loc_cont e M v g ((globalConditions hp).lc _)⟩

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.arrow_cont
#print axioms ECPoints.Global.Prime.Excision.added_pro
#print axioms ECPoints.Global.Prime.Excision.scalar
