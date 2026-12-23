import MRField.Release.Bridge.ProcyclicDescent
import MRField.Release.Bridge.ProcyclicArchive
import MRField.Release.Bridge.ConnectingExact

/-!
# Change of support for the archived compact complex

A larger global group maps onto the old one. At every retained site
the local group and local action are unchanged. The quotient kills
the new inertias and its kernel is normally topologically generated
by them. No normalization of representatives is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8100

namespace ECPoints.Global
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open Function Module Representation Local.Unramified Procyclic
open scoped Topology

variable {Γ G S T : Type} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]

/-- Support data independent of the coefficient module. Γ is the larger group. -/
structure Support (A : Sites Γ T) (π : Γ →* G) (S : Type) where
  old : S ↪ T
  q₀ : S
  q₁ : S
  distinct : q₀ ≠ q₁
  quotient : Topology.IsQuotientMap π
  closed : IsClosed (π.ker : Set Γ)
  kill : ∀ v ∉ Set.range old, ∀ i ∈ A.inertia v, π (A.loc v i) = 1
  generate : ∀ N : Subgroup Γ, N.Normal → IsClosed (N : Set Γ) →
    (∀ v ∉ Set.range old, ∀ i ∈ A.inertia v, A.loc v i ∈ N) → π.ker ≤ N

namespace Support
variable {A : Sites Γ T} {π : Γ →* G} (R : Support A π S)

abbrev sites : Sites G S where
  D s := A.D (R.old s)
  grp s := A.grp (R.old s)
  loc s := π.comp (A.loc (R.old s))
  fr s := A.fr (R.old s)
  inertia s := A.inertia (R.old s)
  q₀ := R.q₀
  q₁ := R.q₁
  distinct := R.distinct

/-- A useful way to make compatible choices for old and new sites. -/
theorem extend {Z : T → Type} (p : ∀ v, Z v → Prop)
    (q : ∀ v, Z v → Prop) (x : ∀ s, Z (R.old s)) (hx : ∀ s, p (R.old s) (x s))
    (h : ∀ v ∉ Set.range R.old, ∃ y : Z v, p v y ∧ q v y) :
    ∃ y : ∀ v, Z v, (∀ v, p v (y v)) ∧
      (∀ s, y (R.old s) = x s) ∧ ∀ v ∉ Set.range R.old, q v (y v) := by
  have hh (v : T) : ∃ y : Z v, p v y ∧
      (∀ (s : S) (e : R.old s = v), y = e ▸ x s) ∧ (v ∉ Set.range R.old → q v y) := by
    by_cases hv : v ∈ Set.range R.old
    · obtain ⟨s,rfl⟩ := hv
      refine ⟨x s,hx s,?_,fun hn => (hn ⟨s,rfl⟩).elim⟩
      intro t e
      obtain rfl := R.old.injective e
      rfl
    obtain ⟨w,hw,hq⟩ := h v hv
    exact ⟨w,hw,fun t e => (hv ⟨t,e⟩).elim,fun _ => hq⟩
  choose y hy using hh
  exact ⟨y,fun v => (hy v).1,fun s => (hy _).2.1 s rfl,fun v => (hy v).2.2⟩

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  {μ : Representation k G V}

/-- Descend a primitive of an inflated cycle, allowing its value at
the identity to be nonzero. The inertial value must agree with it. -/
theorem primitive {z : G → G → V} {b : Γ → V} (lc : LC₁ (𝓝) b)
    (db : d1 (μ.comp π) b = fun g h => z (π g) (π h))
    (inert : ∀ v ∉ Set.range R.old, ∀ i ∈ A.inertia v, b (A.loc v i) = z 1 1) :
    ∃ c : G → V, LC₁ (𝓝) c ∧ d1 μ c = z ∧ c ∘ π = b := by
  let a := z 1 1
  let b' (g : Γ) := b g - a
  let z' (g h : G) := z g h - μ g a
  have lc' : LC₁ (𝓝) b' := fun g => (lc g).mono fun _ h => congrArg (· - a) h
  have e : Inflated π μ z' b' := by
    constructor
    · simp [z',a]
    funext g h
    have hd := congrFun (congrFun db g) h
    change (μ (π g)) (b h) - b (g*h) + b g = z (π g) (π h) at hd
    simp only [d1,b',z',MonoidHom.comp_apply,map_sub,← hd]
    abel
  have ker := R.generate e.kernel inferInstance (e.closed_kernel R.closed lc') (by
    intro v hv i hi
    exact ⟨R.kill v hv i hi,sub_eq_zero.mpr (inert v hv i hi)⟩)
  obtain ⟨c,hc,dc,ec⟩ := e.descend R.quotient lc' (fun _ h => (ker h).2)
  refine ⟨fun g => c g + a,fun g => (hc g).mono fun _ h => congrArg (· + a) h,?_,?_⟩
  · funext g h
    have hd := congrFun (congrFun dc g) h
    change μ g (c h) - c (g*h) + c g = z g h - μ g a at hd
    simp only [d1,map_add]
    rw [sub_eq_iff_eq_add.mp hd.symm]
    abel
  · funext g
    exact (congrArg (· + a) (congrFun ec g)).trans (sub_add_cancel _ _)

/-- Inflate an old cycle, retaining the old coboundaries. -/
def inflate (π : Γ →* G) (hπ : Continuous π) (x : placeCycles μ (𝓝)) :
    placeCycles (μ.comp π) (𝓝) :=
  ⟨x.val ∘ π,fun g => hπ.continuousAt (x.property.1 (π g)),by
    funext g h
    simpa only [d1,comp_apply,MonoidHom.comp_apply,map_mul,Pi.zero_apply]
      using congrFun (congrFun x.property.2 (π g)) (π h)⟩

theorem one_descend (y : placeCycles (μ.comp π) (𝓝))
    (h : ∀ v ∉ Set.range R.old, ∀ i ∈ A.inertia v, y.val (A.loc v i) = 0) :
    ∃ x : placeCycles μ (𝓝), inflate π R.quotient.continuous x = y := by
  obtain ⟨c,hc,dc,e⟩ := R.primitive (z := 0) (μ := μ) y.property.1 y.property.2 h
  exact ⟨⟨c,hc,dc⟩,Subtype.ext e⟩

end Support
end ECPoints.Global

#print axioms ECPoints.Global.Support.primitive
