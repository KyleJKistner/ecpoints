import MRField.Release.ScoutAmbientBase
import MRField.LocalFailure
import MRField.Configured

/-! # Choosing one split field before the exceptional layer is known -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField Ambient Auxiliary MRScout.Residual.Blocks
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (V : SAV.AbVar k)
    (p m : ℕ) [hp : Fact p.Prime]
local notation "K₀" => Arch.number k
local notation "back" => MulEquiv.toMonoidHom (MulEquiv.symm (Arch.group k))

theorem common_layers (l : Fin (m+1) → ℕ)
    (f : ∀ t : Fin (m+1), FixedBase V p t.val (l t)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K₀ ≤ L)
      (s : Setup h (p^(m+1))), (∀ v ∉ s.S, Good V p v.resPrime) ∧
      ∀ t, GKrel K₀ L ≤ ((f t).π.comp back).ker := by
  let π : GK K₀ →* (∀ t, (f t).group) := MonoidHom.pi (fun t => (f t).π.comp back)
  have lc : IsLocallyConstant π := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have ht (t : Fin (m+1)) : ∀ᶠ u in 𝓝 g, π u t = π g t :=
      (IsLocallyConstant.iff_eventually_eq _).mp
        ((f t).lc.comp_continuous (Arch.continuous_back k)) g
    filter_upwards [eventually_all.mpr ht] with u hu using funext hu
  obtain ⟨M,hM,hm,he⟩ := exists_GKrel_eq π.ker (lc {1})
  have : (GKrel K₀ M).Normal := by rw [he]; infer_instance
  obtain ⟨D,hD⟩ := excluded_places (Good V p) K₀ (good_primes V p)
  obtain ⟨L,hL,h,s,hl,hs⟩ := Auxiliary.chosen hm (p^(m+1)) D
  refine ⟨L,hL,h,s,fun v hv => hD v (fun hd => hv (hs hd)),fun t g hg => ?_⟩
  have h₁ : g ∈ GKrel K₀ M := (GKrel_le_iff h).mpr hl hg
  rw [he] at h₁
  exact congrFun (MonoidHom.mem_ker.mp h₁) t

end MRField.Sampling
#print axioms MRField.Sampling.common_layers
