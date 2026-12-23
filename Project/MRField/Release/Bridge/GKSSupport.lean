import MRField.Release.Bridge.Support
import MRField.Release.Bridge.ProcyclicGlobal

/-!
# Enlarging actual support in the maximal unramified quotient

Keep a choice of two distinct old sites and a degree-one lift at
each finite place. The kernel is normally topologically generated
by inertia at the newly allowed places.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8200

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer Primitive Boundary
open Function Procyclic ECPoints.Local.Unramified
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {S T : Set (FinPlace K)}

structure Marks (S : Set (FinPlace K)) where
  q₀ : S
  q₁ : S
  distinct : q₀ ≠ q₁

def frobenius (v : FinPlace K) : localGal K (pointAt v) :=
  (localDegree_surjective K (pointAt v) (Multiplicative.ofAdd 1)).choose

abbrev sites (M : Marks S) : Sites (GKS S) S where
  D v := localGal K (pointAt v.val)
  grp _ := inferInstance
  loc v := quotientLoc S (pointAt v.val)
  fr v := frobenius v.val
  inertia v := (inertia v.val.resPrime.val).subgroupOf (localGal K (pointAt v.val))
  q₀ := M.q₀
  q₁ := M.q₁
  distinct := M.distinct

def degree (M : Marks S) (v : S) : Degree ((sites M).inertia v) ((sites M).fr v) :=
  ⟨localDegree K (pointAt v.val),continuous_localDegree K _,ker_localDegree K _,
    (localDegree_surjective K (pointAt v.val) (Multiplicative.ofAdd 1)).choose_spec⟩

variable (i : S ⊆ T)

def projection : GKS T →* GKS S :=
  QuotientGroup.map (ramKernel T) (ramKernel S) (MonoidHom.id _)
    (ramKernel_le_normal (N := ramKernel S) T inferInstance (fun _ h =>
      inertiaGroup_le_ramKernel S (fun h' => h (i h'))))

theorem projection_quotient : Topology.IsQuotientMap (projection i) :=
  (QuotientGroup.isQuotientMap_mk (ramKernel T)).of_comp_isQuotientMap
    (QuotientGroup.isQuotientMap_mk (ramKernel S))

def Marks.extend (M : Marks S) (j : S ⊆ T) : Marks T :=
  ⟨Set.inclusion j M.q₀,Set.inclusion j M.q₁,
    fun h => M.distinct (Set.inclusion_injective j h)⟩

abbrev old : S ↪ T := ⟨Set.inclusion i,Set.inclusion_injective i⟩

omit [NumberField K] in
theorem outside (v : T) (h : v ∉ Set.range (old i)) : v.val ∉ S :=
  fun hv => h ⟨⟨v.val,hv⟩,Subtype.ext rfl⟩

def support (M : Marks S) : Support (sites (M.extend i)) (projection i) S where
  old := old i
  q₀ := M.q₀
  q₁ := M.q₁
  distinct := M.distinct
  quotient := projection_quotient i
  closed := isClosed_singleton.preimage (projection_quotient i).continuous
  kill v hv g hg := inertia_quotientLoc S (pointAt v.val)
    (by rw [finPlace_pointAt]; exact outside i v hv) g hg
  generate N hn hc hi := by
    let r := QuotientGroup.mk' (ramKernel T)
    let L := N.comap r
    have closed : IsClosed (L : Set (GK K)) := hc.preimage QuotientGroup.continuous_mk
    have sub : ramKernel S ≤ L := by
      apply ramKernel_le_normal S closed
      intro v hv
      by_cases ht : v ∈ T
      · let t : T := ⟨v,ht⟩
        have new : t ∉ Set.range (old i) := by
          rintro ⟨s,e⟩
          have he : s.val = v := congrArg Subtype.val e
          exact hv (he ▸ s.property)
        rintro _ ⟨g,hg,rfl⟩
        exact hi t new g hg
      intro g hg
      change r g ∈ N
      rw [show r g = 1 from (QuotientGroup.eq_one_iff _).mpr
        (inertiaGroup_le_ramKernel T ht hg)]
      exact N.one_mem
    intro g hg
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel T) g
    exact sub ((QuotientGroup.eq_one_iff _).mp hg)

theorem old_sites (M : Marks S) : (support i M).sites = sites M := rfl

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.support
