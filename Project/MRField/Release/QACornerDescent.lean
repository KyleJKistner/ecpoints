import MRField.Release.QACornerCore
import MRField.Arch
import OAI.NumberTheory.Transcendence.Arith.MaxUnramified

/-!
# Descent of the old scalar cup

Only the old two cocycles need to vanish on all omitted inertia. Their
coefficient actions need no separate ramification or continuity tests.
In particular the same argument works when some other sheet ramifies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400
namespace QACorner
open MRField.Arch MRChecks.Cochains
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Topology
variable {k : Type} [Field k] [NumberField k]
    {M N C : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup C]
local notation "G" => SAV.GK k
local notation "K" => number k
local notation "γ" => MulEquiv.symm (group k)
variable (S : Set (FinPlace (number k)))

def restrictGroup : G →* GKS S :=
  (QuotientGroup.mk' (ramKernel S)).comp (group k).toMonoidHom

theorem restrictGroup_onto : Surjective (restrictGroup S) :=
  (QuotientGroup.mk'_surjective _).comp (group k).surjective

theorem restrictGroup_continuous : Continuous (restrictGroup S) :=
  (QuotientGroup.isQuotientMap_mk _).continuous.comp (continuous_group k)

def localMap {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ) : localGal K e →* G := by
  exact MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (group k))) (resK (number k) e)

/-- A condition on the individual cochain, at all embeddings over the
omitted finite places. -/
def Quiet (x : G → M) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ), finPlace K e ∉ S →
    ∀ g : localGal K e, g.val ∈ inertia ℓ → x (localMap (k := k) e g) = 0

def Descends (x : G → M) :=
  ∃ b : GKS S → M, IsLocallyConstant b ∧ ∀ g, b (restrictGroup S g) = x g

theorem localMap_proj {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ) (g : localGal K e) :
    restrictGroup S (localMap (k := k) e g) = QuotientGroup.mk' (ramKernel S) (resK K e g) := by
  change QuotientGroup.mk' (ramKernel S) (group k (γ (resK K e g))) = _
  rw [MulEquiv.apply_symm_apply]

theorem omitted {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
    (v : finPlace K e ∉ S) (g : localGal K e) (h : g.val ∈ inertia ℓ) :
    restrictGroup S (localMap (k := k) e g) = 1 := by
  rw [localMap_proj]
  exact (QuotientGroup.eq_one_iff _).mpr (inertiaAt_le_ramKernel S v ⟨g,h,rfl⟩)

omit [AddCommGroup M] in
theorem Descends.lc {x : G → M} (h : Descends S x) : IsLocallyConstant x := by
  obtain ⟨b,lb,hb⟩ := h
  have e : x = b ∘ restrictGroup S := (funext hb).symm
  rw [e]
  exact lb.comp_continuous (restrictGroup_continuous S)

omit [AddCommGroup M] in
theorem Descends.equal {x : G → M} (h : Descends S x) {g t : G}
    (e : restrictGroup S g = restrictGroup S t) : x g = x t := by
  obtain ⟨b,_,hb⟩ := h
  rw [← hb,← hb t,e]

theorem Descends.quiet {x : G → M} (h : Descends S x) (one : x 1 = 0) : Quiet S x := by
  intro ℓ hℓ e v g hg
  exact (Descends.equal S h ((omitted S e v g hg).trans (map_one _).symm)).trans one

variable [DistribMulAction (SAV.GK k) M]

theorem descend {x : G → M} (cx : Crossed x) (lx : IsLocallyConstant x) (hx : Quiet S x) :
    Descends S x := by
  have zero : x 1 = 0 := by
    have e := cx 1 1
    rw [one_mul,one_smul] at e
    exact add_left_cancel (show x 1 + x 1 = x 1 + 0 by rw [← e,add_zero])
  let H : Subgroup (GK K) := {
    carrier := {a | x (γ a) = 0}
    one_mem' := by change x (γ 1) = 0; rw [map_one,zero]
    mul_mem' := by
      intro a b ha hb
      change x (γ (a*b)) = 0
      rw [map_mul,cx,show x (γ a) = 0 from ha,show x (γ b) = 0 from hb,smul_zero,zero_add]
    inv_mem' := by
      intro a ha
      change x (γ a⁻¹) = 0
      have e := cx (γ a⁻¹) (γ a)
      rw [← map_mul,inv_mul_cancel,map_one,zero,show x (γ a) = 0 from ha,smul_zero,add_zero] at e
      exact e.symm }
  have h : ramKernel S ≤ H := by
    apply ramKernel_le S ((lx.comp_continuous (continuous_back k)).isClosed_fiber 0)
    rintro ℓ hℓ e v _ ⟨g,hg,rfl⟩
    exact hx e v g hg
  let q := QuotientGroup.mk' (ramKernel S)
  obtain ⟨r,hr⟩ := (QuotientGroup.mk'_surjective (ramKernel S)).hasRightInverse
  let b := fun u => x (γ (r u))
  have e (a : GK K) : b (q a) = x (γ a) := by
    have eq : q (a⁻¹*r (q a)) = 1 := by
      rw [map_mul,map_inv,show q (r (q a)) = q a from hr _,inv_mul_cancel]
    have hz : x (γ (a⁻¹*r (q a))) = 0 := h ((QuotientGroup.eq_one_iff _).mp eq)
    have t := cx (γ a) (γ (a⁻¹*r (q a)))
    rw [← map_mul,mul_inv_cancel_left,hz,smul_zero,add_zero] at t
    exact t
  refine ⟨b,?_,fun g => (e (group k g)).trans (congrArg x ((group k).symm_apply_apply g))⟩
  intro U
  rw [← (QuotientGroup.isQuotientMap_mk (ramKernel S)).isOpen_preimage]
  change IsOpen ((b ∘ q) ⁻¹' U)
  rw [show b ∘ q = x ∘ γ from funext e]
  exact (lx.comp_continuous (continuous_back k)) U

omit [DistribMulAction (SAV.GK k) M] in
theorem cup_descend [DistribMulAction (SAV.GK k) N] (B : M →+ N →+ C)
    {x : G → M} {y : G → N} (hy : Crossed y) (dx : Descends S x) (dy : Descends S y) :
    ∃ a : GKS S → GKS S → C, IsLocallyConstant (uncurry a) ∧
      ∀ g t, a (restrictGroup S g) (restrictGroup S t) = cup B x y g t := by
  obtain ⟨u,lu,eu⟩ := dx
  obtain ⟨v,lv,ev⟩ := dy
  refine ⟨fun g t => B (u g) (v (g*t) - v g),?_,?_⟩
  · exact (lu.comp_continuous continuous_fst).comp₂
      ((lv.comp_continuous continuous_mul).sub (lv.comp_continuous continuous_fst))
      (fun x y => B x y)
  intro g t
  dsimp only
  rw [eu,← map_mul,ev,ev,hy,add_sub_cancel_left]
  rfl

end QACorner
#print axioms QACorner.omitted
#print axioms QACorner.descend
#print axioms QACorner.cup_descend
#print axioms QACorner.Descends.quiet
