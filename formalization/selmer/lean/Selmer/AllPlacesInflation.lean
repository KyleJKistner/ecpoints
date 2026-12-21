import Selmer.FibreSubgroup

/-!
# Inflation with omitted inertia groups

For a continuous quotient q of groups, with the final topology on its target,
the image on continuous H¹ consists exactly of classes trivial on a family of
inertia subgroups topologically normally generating its kernel. The coefficient
module can be infinite. Continuity of each cocycle suffices to pass from the
normal closure to its topological closure.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.AllPlaces
open Filter Primitive Bar FibreSubgroup

variable {Γ Λ R D J : Type*} [Group Γ] [Group Λ] [CommRing R] [AddCommGroup D] [Module R D]
  {N : Γ → Filter Γ} {M : Λ → Filter Λ}

section Pullback
variable (H : Γ →* Module.End R D) (K : Λ →* Module.End R D)
  (q : Λ →* Γ) (cont : ∀ a, Tendsto q (M a) (N (q a))) (compat : ∀ a, K a = H (q a))

def pullZ : cycles H N →ₗ[R] cycles K M where
  toFun x := ⟨x.val ∘ q,fun g => (cont g).eventually
    ((show LC₁ N x.val from x.property.1) (q g)),by
      change d1 K (x.val ∘ q) = 0
      have hx : d1 H x.val = 0 := x.property.2
      funext g h
      simpa only [d1,Function.comp_apply,compat,map_mul] using
        congrFun (congrFun hx (q g)) (q h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include compat in
theorem pull_d0 (w : D) : d0 K w = d0 H w ∘ q := by
  funext g
  simp only [d0,Function.comp_apply,compat]

/-- Pullback on ordinary continuous H¹, also used to restrict to inertia. -/
def pullH : H1 H N →ₗ[R] H1 K M :=
  (boundaries H N).liftQ ((boundaries K M).mkQ ∘ₗ pullZ H K q cont compat) (by
    rintro x ⟨w,e⟩
    apply (class_zero (pullZ H K q cont compat x)).mpr
    exact ⟨w,(pull_d0 H K q compat w).trans (congrArg (· ∘ q) e)⟩)

theorem pullH_mk (x : cycles H N) :
    pullH H K q cont compat ((boundaries H N).mkQ x) =
      (boundaries K M).mkQ (pullZ H K q cont compat x) := rfl

theorem pullH_injective (onto : Function.Surjective q) :
    Function.Injective (pullH H K q cont compat) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨a,rfl⟩ := (boundaries H N).mkQ_surjective x
  rw [pullH_mk,class_zero,class_zero]
  rintro ⟨w,e⟩
  rw [pull_d0 H K q compat] at e
  refine ⟨w,funext fun g => ?_⟩
  obtain ⟨b,rfl⟩ := onto g
  exact congrFun e b

end Pullback

/-- The image of the omitted inertia groups normally generates a dense
subgroup of the kernel. The topology is specified by neighbourhood filters. -/
structure Cover (q : Λ →* Γ) (N : Γ → Filter Γ) (M : Λ → Filter Λ)
    (I : J → Subgroup Λ) : Prop where
  onto : Function.Surjective q
  cont : ∀ a, Tendsto q (M a) (N (q a))
  final : ∀ U : Set Γ, (∀ a, q a ∈ U → q ⁻¹' U ∈ M a) → ∀ g ∈ U, U ∈ N g
  killed : ∀ j, I j ≤ q.ker
  dense : ∀ a ∈ q.ker, ∀ U ∈ M a,
    ∃ b ∈ Subgroup.normalClosure (⋃ j, (I j : Set Λ)), b ∈ U

namespace Cover
variable {q : Λ →* Γ} {I : J → Subgroup Λ} (Q : Cover q N M I)

include Q in
theorem continuous_descent {W : Type*} (x : Γ → W) (hx : LC₁ M (x ∘ q)) :
    LC₁ N x := by
  intro g
  apply Q.final {h | x h = x g} _ g rfl
  intro a ha
  exact (hx a).mono fun _ h => h.trans ha

variable (H : Γ →* Module.End R D)

/-- The linear map induced by the quotient on global classes. -/
def inflate : H1 H N →ₗ[R] H1 (H.comp q) M :=
  pullH H (H.comp q) q Q.cont (fun _ => rfl)

theorem injective : Function.Injective (Q.inflate H) :=
  pullH_injective H (H.comp q) q Q.cont (fun _ => rfl) Q.onto

end Cover

/-- Neighbourhoods on any subgroup, with the induced topology. -/
def induced (M : Λ → Filter Λ) (U : Subgroup Λ) (u : U) : Filter U :=
  Filter.comap U.subtype (M u.val)

def onSubgroup (K : Λ →* Module.End R D) (M : Λ → Filter Λ) (U : Subgroup Λ) :
    H1 K M →ₗ[R] H1 (K.comp U.subtype) (induced M U) :=
  pullH K (K.comp U.subtype) U.subtype (fun _ => tendsto_comap) (fun _ => rfl)

section Cocycle
variable {H : Γ →* Module.End R D} {q : Λ →* Γ} (z : cycles (H.comp q) M)

theorem crossed (a b : Λ) : z.val (a*b) = z.val a + H (q a) (z.val b) := by
  have h := congrFun (congrFun (show d1 (H.comp q) z.val = 0 from z.property.2) a) b
  change H (q a) (z.val b) - z.val (a*b) + z.val a = 0 at h
  exact sub_eq_zero.mp (by rw [← neg_eq_zero,← h]; abel)

theorem at_one {G : Type*} [Group G] {K : G →* Module.End R D}
    {T : G → Filter G} (x : cycles K T) : x.val 1 = 0 := by
  have h := congrFun (congrFun (show d1 K x.val = 0 from x.property.2) 1) 1
  simpa only [d1,map_one,Module.End.one_apply,one_mul,sub_self,zero_add,Pi.zero_apply] using h

/-- Inside the kernel the cocycle is a homomorphism. Its zero subgroup is
normal even in the full group. -/
def zeroKernel : Subgroup Λ where
  carrier := {a | q a = 1 ∧ z.val a = 0}
  one_mem' := ⟨q.map_one,at_one z⟩
  mul_mem' := by
    rintro a b ⟨ha,ua⟩ ⟨hb,ub⟩
    exact ⟨by rw [map_mul,ha,hb,one_mul],by rw [crossed,ua,ub,map_zero,zero_add]⟩
  inv_mem' := by
    rintro a ⟨ha,ua⟩
    refine ⟨by rw [map_inv,ha,inv_one],?_⟩
    have h := crossed z a⁻¹ a
    rw [inv_mul_cancel,at_one,ua,map_zero,add_zero] at h
    exact h.symm

instance zeroKernel_normal : (zeroKernel z).Normal where
  conj_mem := by
    rintro a ⟨ha,ua⟩ b
    change q (b*a*b⁻¹) = 1 ∧ z.val (b*a*b⁻¹) = 0
    constructor
    · rw [map_mul,map_mul,ha,mul_one,← map_mul,mul_inv_cancel,map_one]
    · rw [crossed,crossed,ua,map_zero,add_zero,map_mul,ha,mul_one,← crossed,
        mul_inv_cancel,at_one]

theorem onSubgroup_zero (U : Subgroup Λ) (hU : U ≤ q.ker) :
    onSubgroup (H.comp q) M U ((boundaries (H.comp q) M).mkQ z) = 0 ↔
      ∀ a ∈ U, z.val a = 0 := by
  unfold onSubgroup
  rw [pullH_mk,class_zero]
  constructor
  · rintro ⟨w,hw⟩ a ha
    have e := congrFun hw (⟨a,ha⟩ : U)
    change H (q a) w - w = z.val a at e
    rw [MonoidHom.mem_ker.mp (hU ha),map_one,Module.End.one_apply,sub_self] at e
    exact e.symm
  · intro h
    refine ⟨0,?_⟩
    funext a
    change H (q a.val) 0 - 0 = z.val a.val
    rw [map_zero,sub_zero,h a.val a.property]

end Cocycle

namespace Cover
variable {q : Λ →* Γ} {I : J → Subgroup Λ} (Q : Cover q N M I)
  {H : Γ →* Module.End R D} (z : cycles (H.comp q) M)
  (unram : ∀ j, onSubgroup (H.comp q) M (I j) ((boundaries (H.comp q) M).mkQ z) = 0)

include Q unram in
theorem vanishes (a : Λ) (ha : q a = 1) : z.val a = 0 := by
  have hn : Subgroup.normalClosure (⋃ j, (I j : Set Λ)) ≤ zeroKernel z := by
    apply Subgroup.normalClosure_le_normal
    intro b hb
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    exact ⟨MonoidHom.mem_ker.mp (Q.killed j hj),
      (onSubgroup_zero z (I j) (Q.killed j)).mp (unram j) b hj⟩
  have hz : LC₁ M z.val := z.property.1
  obtain ⟨b,hb,e⟩ := Q.dense a (MonoidHom.mem_ker.mpr ha) _ (hz a)
  exact (show z.val b = z.val a from e).symm.trans (hn hb).2

include Q unram in
theorem constant_fibres (a b : Λ) (h : q a = q b) : z.val a = z.val b := by
  have e := crossed z a (a⁻¹*b)
  have hk : q (a⁻¹*b) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
  rw [mul_inv_cancel_left,Q.vanishes z unram _ hk,map_zero,add_zero] at e
  exact e.symm

include Q unram in
/-- Descent of the cocycle as a continuous function, before taking its class. -/
theorem descend : ∃ x : cycles H N, x.val ∘ q = z.val := by
  choose s hs using Q.onto
  let x := z.val ∘ s
  have pull (a : Λ) : x (q a) = z.val a := Q.constant_fibres z unram _ _ (hs (q a))
  have eq : x ∘ q = z.val := funext pull
  refine ⟨⟨x,Q.continuous_descent x ?_,?_⟩,eq⟩
  · rw [eq]
    exact z.property.1
  · change d1 H x = 0
    funext a b
    obtain ⟨g,rfl⟩ := Q.onto a
    obtain ⟨h,rfl⟩ := Q.onto b
    simp only [d1,← map_mul,pull,crossed,Pi.zero_apply]
    abel

/-- Image criterion on ordinary continuous H¹, using restrictions of classes. -/
theorem image_iff (y : H1 (H.comp q) M) :
    (∃ x, Q.inflate H x = y) ↔ ∀ j, onSubgroup (H.comp q) M (I j) y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ j
    obtain ⟨a,rfl⟩ := (boundaries H N).mkQ_surjective x
    let z := pullZ H (H.comp q) q Q.cont (fun _ => rfl) a
    apply (onSubgroup_zero z (I j) (Q.killed j)).mpr
    intro g hg
    change a.val (q g) = 0
    rw [MonoidHom.mem_ker.mp (Q.killed j hg),at_one]
  · obtain ⟨z,rfl⟩ := (boundaries (H.comp q) M).mkQ_surjective y
    intro hz
    obtain ⟨a,ha⟩ := Q.descend z hz
    refine ⟨(boundaries H N).mkQ a,?_⟩
    unfold inflate
    rw [pullH_mk]
    exact congrArg (boundaries (H.comp q) M).mkQ (Subtype.ext ha)

end Cover
end Selmer.AllPlaces

#print axioms Selmer.AllPlaces.pullH_injective
#print axioms Selmer.AllPlaces.Cover.continuous_descent
#print axioms Selmer.AllPlaces.Cover.injective
#print axioms Selmer.AllPlaces.onSubgroup_zero
#print axioms Selmer.AllPlaces.Cover.vanishes
#print axioms Selmer.AllPlaces.Cover.descend
#print axioms Selmer.AllPlaces.Cover.image_iff
