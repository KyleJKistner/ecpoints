import MRField.Release.QACornerOldSupport
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

/-!
# One choice of prolongation suffices for old descent

The residual action is trivial on omitted inertia. Work with the
crossed homomorphism after reducing all coefficients, so that the
higher-order normalizations need not be preserved under conjugation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace QACorner
open Finset MRChecks MRChecks.Cochains MRChecks.Expansion
open MRField.Arch OAI.NumberTheory.Transcendence Arith Arith.Local

theorem zero_conj {G V : Type} [Group G] [AddCommGroup V] [DistribMulAction G V]
    {x : G → V} (h : Crossed x) {a : G}
    (zero : x a = 0) (fixed : ∀ u : V, a • u = u) (g : G) :
    x (g * a * g⁻¹) = 0 := by
  have c := h (g*a*g⁻¹) g
  rw [mul_assoc (g*a),inv_mul_cancel,mul_one,h g a,zero,smul_zero,add_zero,
    mul_smul,mul_smul,fixed,smul_inv_smul] at c
  exact add_right_cancel (c.symm.trans (zero_add _).symm)

variable {k : Type} [Field k] [NumberField k] (S : Set (FinPlace (number k)))
    {V : Type} [AddCommGroup V] [DistribMulAction (SAV.GK k) V]
local notation "𝓚" => number k

theorem quiet_of_prolongation {x : SAV.GK k → V} (h : Crossed x)
    (d : ∀ v ∉ S, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : qbar →+* Qpbar ℓ), finPlace 𝓚 e = v ∧
      ∀ a : localGal 𝓚 e, a.val ∈ inertia ℓ →
        x (localMap (k := k) e a) = 0 ∧ ∀ u : V, localMap (k := k) e a • u = u) :
    Quiet S x := by
  intro ℓ _ e hv a ha
  obtain ⟨q,fq,i,eq,z⟩ := d _ hv
  obtain ⟨σ,t⟩ := exists_conjFrob eq
  obtain ⟨b,eb⟩ := (MulAut.conj σ).surjective (resK 𝓚 e a)
  have ib : b ∈ inertiaAt 𝓚 i := (t.inertia b).mpr (by rw [eb]; exact ⟨a,ha,rfl⟩)
  obtain ⟨c,hc,rfl⟩ := ib
  obtain ⟨zc,fc⟩ := z c hc
  change x ((group k).symm (resK 𝓚 e a)) = 0
  rw [← eb,MulAut.conj_apply,map_mul,map_mul,map_inv]
  exact zero_conj h zc fc _

variable {ι R U T : Type} [DecidableEq ι] [CommRing R] [AddCommGroup U] [Module R U]
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J (SAV.GK k) U} {s : R →+* ZMod p}
    [Module (ZMod p) V] [AddCommGroup T] [DistribMulAction (SAV.GK k) T]
    (X : Levels F s V T)

omit [NumberField k] in
theorem Levels.old_fixed_action {a : SAV.GK k}
    (scalar : ∀ i ∈ J, F.digit s a i = 0) (fix : ∀ u : V, a • u = u) :
    letI := X.oldAction
    ∀ u : Poly.Coeff J V, a • u = u := by
  let := X.oldAction
  intro u
  apply Poly.ext
  intro I hi
  have eq := X.read_action a u I hi
  rw [ignore_twists _ _ (fun i h => Or.inl (scalar i h)) _ _ hi,fix] at eq
  exact eq

/-- Conditions at a single chosen embedding. The old table is allowed
to have a common nonzero integral part at the anchor generator. -/
def Levels.Calm {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ) : Prop :=
  ∀ a : localGal 𝓚 e, a.val ∈ inertia ℓ →
    F.OldSilent (localMap (k := k) e a) ∧
    (∀ i ∈ J, F.digit s (localMap (k := k) e a) i = 0) ∧
    ∀ u : V, localMap (k := k) e a • u = u

theorem Levels.quiet_selected
    (d : ∀ v ∉ S, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : qbar →+* Qpbar ℓ),
      finPlace 𝓚 e = v ∧ Levels.Calm (F := F) (s := s) (V := V) e) :
    Quiet S X.oldVector := by
  let := X.oldAction
  apply quiet_of_prolongation S (crossed X.box)
  intro v hv
  obtain ⟨ℓ,hℓ,e,eq,h⟩ := d v hv
  refine ⟨ℓ,hℓ,e,eq,?_⟩
  intro a ha
  obtain ⟨silent,slope,fix⟩ := h a ha
  exact ⟨X.old_zero silent,X.old_fixed_action slope fix⟩

end QACorner
#print axioms QACorner.zero_conj
#print axioms QACorner.quiet_of_prolongation
#print axioms QACorner.Levels.old_fixed_action
#print axioms QACorner.Levels.quiet_selected
