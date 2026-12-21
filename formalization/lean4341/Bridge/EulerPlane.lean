import Bridge.EulerLines
import Bridge.Restriction

/-!
# Vanishing of the local Euler defect away from p

For a reducible plane, apply additivity to the two lines. For an
irreducible plane, the image either has order coprime to p or contains
the negative identity. The latter case follows from the shear argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Representation Function Module
open Selmer Selmer.Scalar ResidualImage

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  (b : FieldBase p q G) {μ : Representation (ZMod p) G V}
local notation "k" => ZMod p

theorem rank_one (ne : p ≠ q) (lc : IsLocallyConstant μ) (d : finrank k V = 1) :
    D b.deg μ = 0 := by
  let e : V ≃ₗ[k] k := LinearEquiv.ofFinrankEq V k (by rw [d,Module.finrank_self])
  let ν : Representation k G k := (e.conjAlgEquiv k).toMonoidHom.comp μ
  have h : μ.Equiv ν := .mk e (fun g => LinearMap.ext fun x => by
    change e (μ g x) = e (μ g (e.symm (e x)))
    rw [e.symm_apply_apply])
  rw [D_iso _ h]
  exact line_zero b ne (lc.comp (e.conjAlgEquiv k))

theorem reducible (ne : p ≠ q) (lc : IsLocallyConstant μ) (d : finrank k V = 2)
    (U : Subrepresentation μ) (h₀ : U ≠ ⊥) (h₁ : U ≠ ⊤) :
    D b.deg μ = 0 := by
  have r : finrank k U.toSubmodule ≠ 0 :=
    fun h => h₀ (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h))
  have s : finrank k U.toSubmodule ≠ finrank k V :=
    fun h => h₁ (Subrepresentation.toSubmodule_injective (Submodule.eq_top_of_finrank_eq h))
  have e := U.toSubmodule.finrank_quotient_add_finrank
  have a : finrank k U.toSubmodule = 1 := by omega
  have c : finrank k (V ⧸ U.toSubmodule) = 1 := by omega
  let seq := sub_seq lc U
  rw [Top.additive b SESUpgrade.assemblyStep seq,rank_one b ne seq.left a,
    rank_one b ne seq.right c,add_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite V] in
theorem alternatives (F : Probe.Frame μ) (two : (2 : k) ≠ 0)
    (hi : μ.IsIrreducible) : (¬ p ∣ μ.ker.index) ∨ ((2 : k) ≠ 0 ∧ ∃ s, ∀ v, μ s v = -v) := by
  have simple : Coprime.SimplePlane (linearAction F.ρ) := by
    intro W stable
    let S : Subrepresentation μ := {
      toSubmodule := W.map F.b.symm.toLinearMap
      apply_mem_toSubmodule := by
        intro g y hy
        obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
        refine Submodule.mem_map.mpr ⟨F.ρ g v, stable g v hv, ?_⟩
        apply F.b.injective
        change F.b (F.b.symm (F.ρ g v)) = F.b (μ g (F.b.symm v))
        rw [F.act,F.b.apply_symm_apply,F.b.apply_symm_apply] }
    rcases hi.eq_bot_or_eq_top S with h|h
    · exact Or.inl <| (Submodule.map_eq_bot_iff (e := F.b.symm)).mp
        (congrArg Subrepresentation.toSubmodule h)
    · exact Or.inr <| (Submodule.map_eq_top_iff (e := F.b.symm)).mp
        (congrArg Subrepresentation.toSubmodule h)
  have eq : μ.ker = F.ρ.ker := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    constructor
    · intro e
      apply LinearEquiv.ext
      intro y
      obtain ⟨x,rfl⟩ := F.b.surjective y
      rw [← F.act,e]
      rfl
    · intro e
      refine LinearMap.ext fun x => F.b.injective ?_
      rw [F.act,e]
      rfl
  rw [eq,Subgroup.index_ker]
  by_cases h : p ∣ Nat.card F.ρ.range
  · obtain ⟨s,_,hs⟩ := Scalar.sign_lift F.ρ (ResidualImage.full F.ρ simple h) two
    exact Or.inr ⟨two,s,fun v => F.b.injective (by rw [F.act,hs,map_neg])⟩
  · exact Or.inl h

theorem plane_zero (ne : p ≠ q) (two : (2 : k) ≠ 0) (lc : IsLocallyConstant μ)
    (F : Probe.Frame μ) (det : μ.ker ≤ b.T.ker) : D b.deg μ = 0 := by
  have d : finrank k V = 2 := by rw [F.b.finrank_eq,finrank_prod,Module.finrank_self]
  have nt : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank k V)
  have ns : Nontrivial (Subrepresentation μ) := ⟨⊥, ⊤, fun e =>
    bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule e)⟩
  by_cases h : ∀ U : Subrepresentation μ, U = ⊥ ∨ U = ⊤
  · have hi : μ.IsIrreducible := .mk h
    exact simple_zero b ne lc hi d det (alternatives F two hi)
  · push Not at h
    obtain ⟨U,h₀,h₁⟩ := h
    exact reducible b ne lc d U h₀ h₁

end ECPoints.Local.Euler
#print axioms ECPoints.Local.Euler.rank_one
#print axioms ECPoints.Local.Euler.reducible
#print axioms ECPoints.Local.Euler.plane_zero
