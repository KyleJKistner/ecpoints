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

section Frame
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
local notation "k" => ZMod p

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {μ : Representation (ZMod p) G V} (F : Probe.Frame μ)

theorem frame_simple (hi : μ.IsIrreducible) :
    Coprime.SimplePlane (linearAction F.ρ) := by
  intro W stable
  let S : Subrepresentation μ := {
    toSubmodule := W.comap F.b.toLinearMap
    apply_mem_toSubmodule := by
      intro g x hx
      change F.b (μ g x) ∈ W
      rw [F.act]
      exact stable g (F.b x) hx }
  rcases hi.eq_bot_or_eq_top S with h|h
  · left
    apply bot_unique
    intro v hv
    obtain ⟨x,rfl⟩ := F.b.surjective v
    have hx : x ∈ S.toSubmodule := hv
    rw [h] at hx
    have he : x = 0 := (Submodule.mem_bot k).mp hx
    rw [he,map_zero]
    exact Submodule.zero_mem _
  · right
    apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := F.b.surjective v
    change x ∈ S.toSubmodule
    rw [h]
    exact Submodule.mem_top

theorem frame_kernel : μ.ker = F.ρ.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro hg
    apply LinearEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := F.b.surjective v
    rw [← F.act,hg]
    rfl
  · intro hg
    exact LinearMap.ext fun x => F.b.injective (by rw [F.act,hg]; rfl)

end Frame

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  (b : FieldBase p q G) {μ : Representation (ZMod p) G V}
local notation "k" => ZMod p

omit [IsTopologicalGroup G] in
theorem rank_one_of_lines
    (hline : ∀ α : Representation k G k, IsLocallyConstant α → D b.deg α = 0)
    (lc : IsLocallyConstant μ) (d : finrank k V = 1) :
    D b.deg μ = 0 := by
  let e : V ≃ₗ[k] k := LinearEquiv.ofFinrankEq V k (by rw [d,Module.finrank_self])
  let ν : Representation k G k := (e.conjAlgEquiv k).toMonoidHom.comp μ
  have h : μ.Equiv ν := .mk e (fun g => LinearMap.ext fun x => by
    change e (μ g x) = e (μ g (e.symm (e x)))
    rw [e.symm_apply_apply])
  rw [D_iso _ h]
  exact hline ν (lc.comp (e.conjAlgEquiv k))

theorem reducible_of_lines
    (hline : ∀ α : Representation k G k, IsLocallyConstant α → D b.deg α = 0)
    (lc : IsLocallyConstant μ) (d : finrank k V = 2)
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
  rw [Top.additive b SESUpgrade.assemblyStep seq,rank_one_of_lines b hline seq.left a,
    rank_one_of_lines b hline seq.right c,add_zero]

theorem rank_one (ne : p ≠ q) (lc : IsLocallyConstant μ) (d : finrank k V = 1) :
    D b.deg μ = 0 :=
  rank_one_of_lines b (fun _ => line_zero b ne) lc d

theorem reducible (ne : p ≠ q) (lc : IsLocallyConstant μ) (d : finrank k V = 2)
    (U : Subrepresentation μ) (h₀ : U ≠ ⊥) (h₁ : U ≠ ⊤) :
    D b.deg μ = 0 :=
  reducible_of_lines b (fun _ => line_zero b ne) lc d U h₀ h₁

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite V] in
theorem alternatives (F : Probe.Frame μ) (two : (2 : k) ≠ 0)
    (hi : μ.IsIrreducible) : (¬ p ∣ μ.ker.index) ∨ ((2 : k) ≠ 0 ∧ ∃ s, ∀ v, μ s v = -v) := by
  have simple := frame_simple F hi
  rw [frame_kernel F,Subgroup.index_ker]
  by_cases h : p ∣ Nat.card F.ρ.range
  · obtain ⟨s,_,hs⟩ := Scalar.sign_lift F.ρ (ResidualImage.full F.ρ simple h) two
    exact Or.inr ⟨two,s,fun v => F.b.injective (by rw [F.act,hs,map_neg])⟩
  · exact Or.inl h

theorem by_constituents
    (hline : ∀ α : Representation k G k, IsLocallyConstant α → D b.deg α = 0)
    (lc : IsLocallyConstant μ) (d : finrank k V = 2)
    (irr : μ.IsIrreducible → D b.deg μ = 0) : D b.deg μ = 0 := by
  have nt : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank k V)
  have ns : Nontrivial (Subrepresentation μ) := ⟨⊥, ⊤, fun e =>
    bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule e)⟩
  by_cases h : ∀ U : Subrepresentation μ, U = ⊥ ∨ U = ⊤
  · have hi : μ.IsIrreducible := .mk h
    exact irr hi
  · push Not at h
    obtain ⟨U,h₀,h₁⟩ := h
    exact reducible_of_lines b hline lc d U h₀ h₁

theorem plane_zero (ne : p ≠ q) (two : (2 : k) ≠ 0)
    (lc : IsLocallyConstant μ)
    (F : Probe.Frame μ) (det : μ.ker ≤ b.T.ker) : D b.deg μ = 0 := by
  have d : finrank k V = 2 := by rw [F.b.finrank_eq,finrank_prod,Module.finrank_self]
  exact by_constituents b (fun _ => line_zero b ne) lc d
    (fun hi => simple_zero b ne lc hi d det (alternatives F two hi))

end ECPoints.Local.Euler
#print axioms ECPoints.Local.Euler.rank_one
#print axioms ECPoints.Local.Euler.reducible
#print axioms ECPoints.Local.Euler.plane_zero
