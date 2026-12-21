import Bridge.Support

/-!
# Inflate a compact representative and descend a corrected boundary

At each new place the procyclic theorem gives a continuous primitive.
The lift depends on those choices. The theorem needs no canonical
map of compact groups and does not suppress constants at the identity.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8000

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open Function Module Representation ECPoints.Local.Unramified Procyclic
open scoped Topology

variable {k V Γ Ω S T : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  {π : Γ →* Ω} {μ : Representation k Ω V}
  (R : Support A π S)
  (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))

structure Lift (z : CompactZ2 G) (w : CompactZ2 J) : Prop where
  global_eq : ∀ g h, gl J w.val g h = gl G z.val (π g) (π h)
  old_eq : ∀ s, loc J w.val (R.old s) = loc G z.val s
  inertial : ∀ v ∉ Set.range R.old, ∀ i ∈ A.inertia v,
    loc J w.val v i = gl G z.val 1 1
  invariant : ∀ v ∉ Set.range R.old, ∀ g i, i ∈ A.inertia v →
    loc J w.val v (g*i) = loc J w.val v g

theorem pull_lc {U : Type} {z : Ω → Ω → U} (h : LC₂ (𝓝) z) (hc : Continuous π) :
    LC₂ (𝓝) (fun g h => z (π g) (π h)) := by
  intro g t
  obtain ⟨X,hx,Y,hy,e⟩ := h (π g) (π t)
  exact ⟨π ⁻¹' X,hc.continuousAt hx,π ⁻¹' Y,hc.continuousAt hy,
    fun x hx y hy => e (π x) hx (π y) hy⟩

section Extend
variable [Finite V] [∀ v, IsTopologicalGroup (A.D v)]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  (deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v))

include deg in
theorem extend_cycle (z : CompactZ2 G) : ∃ w : CompactZ2 J, Lift R G J z w := by
  obtain ⟨d,hd⟩ := (closed_iff G _).mp z.property
  have C : Procyclic.Cycle μ (gl G z.val) := ⟨G.act,gl_lc G z.val,d⟩
  let c (g h : Γ) := gl G z.val (π g) (π h)
  let Z (v : T) := A.D v → V
  let p (v : T) (x : Z v) := LC₁ (𝓝) x ∧
    d1 ((μ.comp π).comp (A.loc v)) x = A.restrict₂ c v
  let q (v : T) (x : Z v) := (∀ i ∈ A.inertia v, x i = gl G z.val 1 1) ∧
    ∀ g i, i ∈ A.inertia v → x (g*i) = x g
  have h (v : T) (hv : v ∉ Set.range R.old) : ∃ x, p v x ∧ q v x := by
    have cont : Continuous (π.comp (A.loc v)) :=
      R.quotient.continuous.comp (continuous_iff_continuousAt.mpr (J.loc v))
    obtain ⟨x,hx,dx,_,ii,ri⟩ := C.pull_unramified (deg v hv)
      (π.comp (A.loc v)) cont (R.kill v hv)
    exact ⟨x,⟨hx,dx⟩,ii,ri⟩
  obtain ⟨y,hy,eo,en⟩ := R.extend (Z := Z) p q (loc G z.val)
    (fun s => ⟨loc_lc G z.val s,hd s⟩) h
  have cc := C.pull π R.quotient.continuous
  exact ⟨compactCycle J c y cc.lc (fun v => (hy v).1) cc.cocycle (fun v => (hy v).2),
    fun _ _ => rfl,eo,fun v hv => (en v hv).1,fun v hv => (en v hv).2⟩

end Extend

/-- The allowed correction consists of zero old components and
unramified cocycles at all new places. -/
def Allowed (u : localCycles A (μ.comp π) (fun _ => 𝓝)) : Prop :=
  (∀ s, u.val (R.old s) = 0) ∧
  (∀ v ∉ Set.range R.old, ∀ i ∈ A.inertia v, u.val v i = 0)

theorem descend {z : CompactZ2 G} {w : CompactZ2 J} (h : Lift R G J z w)
    {u : localCycles A (μ.comp π) (fun _ => 𝓝)} (hu : Allowed R u)
    (hz : compactClass J w = connecting J (localClass A (μ.comp π) (fun _ => 𝓝) u)) :
    compactClass G z = 0 := by
  have e : compactClass J (w - liftLocal J u) = 0 :=
    (map_sub (compactClass J) w (liftLocal J u)).trans (sub_eq_zero.mpr hz)
  obtain ⟨b,hb,db,t,ht⟩ := (class_zero J _).mp e
  have db' : d1 (μ.comp π) b = fun g j => gl G z.val (π g) (π j) := by
    rw [db]
    funext g j
    change gl J w.val g j - 0 = _
    rw [sub_zero,h.global_eq]
  have localEq (v : T) (g : A.D v) :
      b (A.loc v g) - (μ (π (A.loc v g)) (t v) - t v) =
      loc J w.val v g - u.val v g := congrFun (congrFun ht v) g
  have inert (v : T) (hv : v ∉ Set.range R.old) (i : A.D v) (hi : i ∈ A.inertia v) :
      b (A.loc v i) = gl G z.val 1 1 := by
    have he := localEq v i
    rw [R.kill v hv i hi,map_one,Module.End.one_apply,sub_self,sub_zero,
      h.inertial v hv i hi,hu.2 v hv i hi,sub_zero] at he
    exact he
  obtain ⟨a,ha,da,ea⟩ := R.primitive hb db' inert
  apply (class_zero G z).mpr
  refine ⟨a,ha,da,t ∘ R.old,?_⟩
  funext s g
  have he := localEq (R.old s) g
  rw [← ea,h.old_eq,hu.1,Pi.zero_apply,sub_zero] at he
  exact he

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.extend_cycle
#print axioms ECPoints.Global.Support.descend
