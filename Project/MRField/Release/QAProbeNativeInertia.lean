import MRField.Release.QAProbeShapeSource
import MRField.MarkChange

/-! Extend a vanishing test at a single §5 mark to all prolongations
of that prime. Local constancy is needed only for the cochain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace QAProbe.Native
open MRField QAInterp MRChecks.Cochains
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local

namespace Inertia
variable {k : Type} [Field k] [NumberField k] {p : ℕ} {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction (GK (Arch.number k)) V]
    (f : GK (Arch.number k) → V) (cross : Crossed f)

local notation "G₀" => GK (Arch.number k)
local notation "φ" => Arch.group k

include cross
omit [Module (ZMod p) V] in
theorem one : f 1 = 0 := by
  have he := cross 1 1
  rw [one_mul,one_smul] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

def zeros (cross : Crossed f) : Subgroup (SAV.GK k) where
  carrier := {g | f (φ g) = 0}
  one_mem' := by change f (φ 1) = 0; rw [map_one,one f cross]
  mul_mem' {a b} ha hb := by
    change f (φ (a*b)) = 0
    rw [map_mul,cross,show f (φ a) = 0 from ha,show f (φ b) = 0 from hb,smul_zero,add_zero]
  inv_mem' {g} hg := by
    change f (φ g⁻¹) = 0
    have eq := cross (φ g⁻¹) (φ g)
    rw [← map_mul,inv_mul_cancel,map_one,one f cross,show f (φ g) = 0 from hg,smul_zero,add_zero] at eq
    exact eq.symm

omit [Module (ZMod p) V] in
theorem power (g : G₀) (idle : ∀ x : V, g • x = x) (n : ℕ) :
    f (g^n) = n • f g := by
  induction n with
  | zero => rw [pow_zero,one f cross,zero_smul]
  | succ n ih => rw [pow_succ',cross,idle,ih,succ_nsmul,add_comm]

omit [Module (ZMod p) V] in
theorem conjugate (g a : G₀) (idle : ∀ x : V, g • x = x)
    (h : f (a*g*a⁻¹) = 0) : f g = 0 := by
  have he := cross (a*g*a⁻¹) a
  rw [inv_mul_cancel_right,h,zero_add,mul_smul] at he
  rw [mul_smul,idle,smul_inv_smul,cross] at he
  have hz := add_left_cancel (he.trans (add_zero _).symm)
  exact (inv_smul_smul a (f g)).symm.trans (by rw [hz,smul_zero])

theorem at_all (lc : IsLocallyConstant f) (w : Site k) (D : Marks k)
    (read : ReadsP p D w)
    (idle : ∀ {q : Nat.Primes} (ι : qbar →+* Qpbar q.val), finPlace (Arch.number k) ι = w →
      ∀ g ∈ inertiaAt (Arch.number k) ι, ∀ x : V, g • x = x)
    (zero : f (φ (D.τ w)) = 0)
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val) (eq : finPlace (Arch.number k) ι = w)
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) : f g = 0 := by
  have hz : Ambient.inertiaRegion (D.emb w) k ≤ zeros f cross := by
    apply read _ ((lc.comp_continuous (Arch.continuous_group k)).isClopen_fiber 0).2 _ zero
    rintro _ ⟨g,hg,rfl⟩
    change f (φ (((φ).symm g)^p)) = 0
    rw [map_pow,MulEquiv.apply_symm_apply,power f cross g (idle _ (D.above _) g hg),
      ← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  obtain ⟨a,ha⟩ := Ambient.conjugator (k := k) ⟨q,ι⟩ ⟨w.resPrime,D.emb w⟩
    (eq.trans (D.above w).symm)
  apply conjugate f cross g (φ a) (idle _ eq _ hg)
  have he : f (φ (a*(φ).symm g*a⁻¹)) = 0 := hz (ha _ ⟨g,hg,rfl⟩)
  rwa [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply] at he
end Inertia
end QAProbe.Native
#print axioms QAProbe.Native.Inertia.one
#print axioms QAProbe.Native.Inertia.zeros
#print axioms QAProbe.Native.Inertia.power
#print axioms QAProbe.Native.Inertia.conjugate
#print axioms QAProbe.Native.Inertia.at_all
