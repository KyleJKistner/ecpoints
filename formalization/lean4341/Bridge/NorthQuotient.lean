import Bridge.NorthAbsolute
import Bridge.GKSDetection
import Bridge.UnramifiedCurve

/-!
# The rational restricted Galois group in North coordinates

At a site v the embedding chosen by pointAt and North.via may differ.
The local group identification is canonical. Their global restrictions
agree after conjugation by the single element shift at that site.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 6200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL
open Function Filter Topology Procyclic Arithmetic
open scoped Classical

variable {s : Set Nat.Primes}
local notation "S" => supQ s

variable (s) in
def π : North.GQ →* GKS (S) := (Detection.pi s).comp absolute.toMulEquiv.toMonoidHom

variable (s) in
theorem π_surjective : Surjective (π s) :=
  (Detection.pi_surjective s).comp absolute.surjective

variable (s) in
theorem π_continuous : Continuous (π s) :=
  (Detection.pi_continuous s).comp absolute.continuous_toFun

variable (s) in
theorem π_quotient : IsQuotientMap (π s) :=
  .of_surjective_continuous (π_surjective s) (π_continuous s)

variable {t : Set Nat.Primes}

lemma π_projection (h : s ⊆ t) (g : North.GQ) :
    projection (show supQ s ⊆ supQ t from fun _ hv => h hv) (π t g) = π s g := rfl

lemma π_tate (p : Nat.Primes) (away : ∀ v ∉ S, ¬v.resPrime.val ∣ p.val) (g : North.GQ) :
    quotientTate (S) p away (π s g) = (North.cycl₁ p g).val :=
  congrArg Units.val (absolute_modCyc p g)

variable (q : Nat.Primes) (ι : qbar →+* Qpbar q)

lemma full_mem (x : North.GLoc q) : x ∈ localGal Bottom ι := by
  rw [show Bottom = ⊥ from rfl,localGal_bot]
  trivial

def localIso : localGal Bottom ι ≃ₜ* North.GLoc q :=
  ⟨{ toFun := fun g => g.val
     invFun := fun x => ⟨x,full_mem q ι x⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl },
    continuous_subtype_val,continuous_id.subtype_mk (full_mem q ι)⟩

lemma localIso_inertia (j : localGal Bottom ι) :
    localIso q ι j ∈ North.inertia q ↔ j.val ∈ inertia q := by
  rw [Curve.local_inertia_eq]
  rfl

variable (s) in
theorem π_loc (j : localGal Bottom ι) :
    π s ((shift q ι)⁻¹ * North.loc q (localIso q ι j) * shift q ι) =
      quotientLoc (S) ι j := by
  change Detection.pi s (absolute _) = _
  rw [shifted_loc]
  rfl

variable (s) in
theorem π_via (j : North.GLoc q) :
    π s (North.loc q j) = quotientLoc (S) (point q) ((localIso q (point q)).symm j) := by
  change Detection.pi s (absolute _) = _
  rw [absolute_loc]
  rfl

theorem π_inertia (h : q ∉ s) (j : North.GLoc q) (hj : j ∈ North.inertia q) :
    π s (North.loc q j) = 1 := by
  rw [π_via]
  apply inertia_quotientLoc
  · intro hv
    exact h ((Detection.support_finPlace Bottom (point q)).mp hv)
  · rw [Curve.local_inertia_eq] at hj
    exact hj

def atPlace (v : FinPlace Bottom) := shift v.resPrime (pointAt v)
def identify (v : FinPlace Bottom) := localIso v.resPrime (pointAt v)

variable (s) in
theorem π_site (v : FinPlace Bottom) (j : localGal Bottom (pointAt v)) :
    π s ((atPlace v)⁻¹ * North.loc v.resPrime (identify v j) * atPlace v) =
      quotientLoc (S) (pointAt v) j :=
  π_loc s v.resPrime (pointAt v) j

def toNorth : GK Bottom →* North.GQ :=
  absolute.symm.toMulEquiv.toMonoidHom.comp (GK Bottom).subtype

theorem continuous_toNorth : Continuous toNorth :=
  absolute.continuous_invFun.comp continuous_subtype_val

lemma toNorth_site (v : FinPlace Bottom) (j : localGal Bottom (pointAt v)) :
    toNorth (resK Bottom (pointAt v) j) =
      (atPlace v)⁻¹ * North.loc v.resPrime (identify v j) * atPlace v := by
  apply absolute.injective
  exact (absolute.apply_symm_apply (resQ (pointAt v) j)).trans
    (shifted_loc v.resPrime (pointAt v) (identify v j)).symm

lemma inertia_site (N : Subgroup North.GQ) [N.Normal]
    (v : FinPlace Bottom) (h : ∀ j ∈ North.inertia v.resPrime, North.loc v.resPrime j ∈ N) :
    inertiaGroup v ≤ N.comap toNorth := by
  rintro _ ⟨j,hj,rfl⟩
  rw [Subgroup.mem_comap,toNorth_site]
  have e := h (identify v j) ((localIso_inertia v.resPrime (pointAt v) j).mpr hj)
  have m := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ e (atPlace v)⁻¹
  rwa [inv_inv] at m

lemma kernel_site (N : Subgroup North.GQ) [N.Normal] (hc : IsClosed (N : Set North.GQ))
    (h : ∀ q ∉ s, ∀ j ∈ North.inertia q, North.loc q j ∈ N) :
    ramKernel (S) ≤ N.comap toNorth :=
  ramKernel_le_normal (S) (hc.preimage continuous_toNorth)
    (fun v hv => inertia_site N v (h v.resPrime hv))

lemma π_ker_iff (g : North.GQ) :
    g ∈ (π s).ker ↔ Detection.bottom (absolute g) ∈ ramKernel (S) :=
  QuotientGroup.eq_one_iff (N := ramKernel (S)) (Detection.bottom (absolute g))

lemma toNorth_back (g : North.GQ) :
    toNorth (Detection.bottom (absolute g)) = g :=
  absolute.symm_apply_apply g

lemma π_ker_le (N : Subgroup North.GQ) (hk : ramKernel (S) ≤ N.comap toNorth) :
    (π s).ker ≤ N := by
  intro g hg
  have h := hk ((π_ker_iff g).mp hg)
  rw [Subgroup.mem_comap,toNorth_back] at h
  exact h

theorem ker_le_iff (N : Subgroup North.GQ) [N.Normal] (hc : IsClosed (N : Set North.GQ)) :
    (π s).ker ≤ N ↔
      ∀ q ∉ s, ∀ j ∈ North.inertia q, North.loc q j ∈ N := by
  refine ⟨fun h q hq j hj => h ((π s).mem_ker.mpr (π_inertia q hq j hj)),?_⟩
  intro h
  exact π_ker_le N (kernel_site N hc h)

section Lift

variable {M : Type*} [Monoid M] (f : North.GQ →* M)

def Unramified (s : Set Nat.Primes) (f : North.GQ →* M) : Prop :=
  ∀ q ∉ s, ∀ j ∈ North.inertia q, f (North.loc q j) = 1

variable (hc : IsLocallyConstant f) (hf : Unramified s f)

include hc hf in
lemma ram_le : ramKernel (S) ≤ (f.comp toNorth).ker := by
  exact kernel_site f.ker (hc.isClosed_fiber 1) hf

def factor : GKS (S) →* M :=
  QuotientGroup.lift (ramKernel (S)) (f.comp toNorth) (ram_le f hc hf)

lemma factor_π (g : North.GQ) : factor f hc hf (π s g) = f g :=
  congrArg f (absolute.symm_apply_apply g)

lemma factor_comp : (factor f hc hf).comp (π s) = f :=
  MonoidHom.ext (factor_π f hc hf)

lemma factor_lc : IsLocallyConstant (factor f hc hf) := by
  intro V
  rw [← (π_quotient s).isOpen_preimage]
  change IsOpen (⇑((factor f hc hf).comp (π s)) ⁻¹' V)
  rw [factor_comp]
  exact hc V

lemma factor_site (v : FinPlace Bottom) (j : localGal Bottom (pointAt v)) :
    factor f hc hf (quotientLoc (S) (pointAt v) j) =
      f ((atPlace v)⁻¹ * North.loc v.resPrime (identify v j) * atPlace v) := by
  rw [← π_site,factor_π]

lemma unique_factor (h : GKS (S) →* M) (e : h.comp (π s) = f) :
    h = factor f hc hf := by
  apply MonoidHom.ext
  intro g
  obtain ⟨a,rfl⟩ := π_surjective s g
  rw [factor_π]
  exact DFunLike.congr_fun e a

include hc in
theorem exists_factor_iff :
    (∃ h : GKS (S) →* M, IsLocallyConstant h ∧ h.comp (π s) = f) ↔ Unramified s f := by
  constructor
  · rintro ⟨h,_,e⟩ q hq j hj
    rw [← e,MonoidHom.comp_apply,π_inertia q hq j hj,map_one]
  · exact fun u => ⟨factor f hc u,factor_lc f hc u,factor_comp f hc u⟩

end Lift
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.π_quotient
#print axioms ECPoints.Global.NorthBridge.π_tate
#print axioms ECPoints.Global.NorthBridge.π_site
#print axioms ECPoints.Global.NorthBridge.ker_le_iff
#print axioms ECPoints.Global.NorthBridge.exists_factor_iff
