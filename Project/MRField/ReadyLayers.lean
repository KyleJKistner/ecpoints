import MRField.CommonLayers

/-! # The final fixed quotient has exactly the kernel used in every slot law -/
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

variable {V p m} {d l : ℕ}
  {L : IntermediateField ℚ ℂ} [NumberField L]

theorem refine_base (f : FixedBase V p d l) [hn : (GKrel K₀ L).Normal]
    (hf : GKrel K₀ L ≤ (f.π.comp back).ker) :
    ∃ b : FixedBase V p d l, (b.π.comp back).ker = GKrel K₀ L := by
  let U := GKrel K₀ L
  let π := QuotientGroup.mk' U
  have : Finite (GK K₀ ⧸ U) := Subgroup.quotient_finite_of_isOpen U isOpen_GKrel
  let _ := Fintype.ofFinite (GK K₀ ⧸ U)
  have : DiscreteTopology (GK K₀ ⧸ U) := QuotientGroup.discreteTopology isOpen_GKrel
  have lc : IsLocallyConstant π :=
    (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk
  let q := π.comp (Arch.group k).toMonoidHom
  have hq : q.ker ≤ f.π.ker := by
    intro g hg
    have ht : (Arch.group k) g ∈ (f.π.comp back).ker :=
      hf ((QuotientGroup.eq_one_iff (N := U) (Arch.group k g)).mp hg)
    simpa only [MonoidHom.mem_ker,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using ht
  refine ⟨{ group := GK K₀ ⧸ U
            π := q
            onto := (QuotientGroup.mk'_surjective U).comp (Arch.group k).surjective
            lc := lc.comp_continuous (Arch.continuous_group k)
            cycl := fun g hg => f.cycl g (hq hg)
            second := fun N g hg => f.second N g (hq hg) },?_⟩
  change (q.comp back).ker = U
  ext g
  change π ((Arch.group k) ((Arch.group k).symm g)) = 1 ↔ g ∈ U
  rw [MulEquiv.apply_symm_apply]
  exact QuotientGroup.eq_one_iff (N := U) g

variable (V p m) in
theorem layers_ready :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K₀ ≤ L)
      (s : Setup h (p^(m+1))), (∀ v ∉ s.S, Good V p v.resPrime) ∧
      ∀ d < m+1, ∃ (l : ℕ) (b : FixedBase V p d l),
        optimal V p d l ∧ (b.π.comp back).ker = GKrel K₀ L := by
  choose l hl using (fun t : Fin (m+1) => Ambient.height V p t.val)
  let f := fun t : Fin (m+1) => Classical.choice (fixed_base V p t.val (l t))
  obtain ⟨L,hL,h,s,hg,hf⟩ := common_layers V p m l f
  have := s.gal
  refine ⟨L,hL,h,s,hg,fun d hd => ?_⟩
  let t : Fin (m+1) := ⟨d,hd⟩
  obtain ⟨b,he⟩ := refine_base (f t) (hf t)
  exact ⟨l t,b,hl t,he⟩

end MRField.Sampling
#print axioms MRField.Sampling.layers_ready
