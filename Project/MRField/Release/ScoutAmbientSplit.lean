import MRField.Release.ScoutAmbientInput
import MRField.Release.ScoutBlockFull
import MRField.Release.ScoutBlockMiss

/-!
# A split-prime saving for the actual sampled block

The fixed-level hypothesis concerns just the neutral action on level
two of the candidate. The phase at the chosen inertia element is the
inverse generator in the convention of MRField.Twist.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace MRScout.Residual.Blocks
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField MRField.Ambient MRField.Isogeny MRField.Orbit MRField.Change
open Module Function Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {A : SAV.AbVar F}
    {p a l : ℕ} [hp : Fact p.Prime] (N : Candidates A p a l)
    (H : Block N)
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)

attribute [local instance] vector
variable (T : Subgroup (GK (Arch.number F))) (odd : 2 < p)
  (θ : Labels F p a) (s : Finset Marked)

variable (v : Marked) {W : Pool N H}
local notation "U" => groupAt F v
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)
local notation "γ" => (generator (p^(a+1)))⁻¹

variable (fixed : Transport.split_second N (groupAt F v))

include fixed in
theorem split_first : ∀ g ∈ decompAt B v.2, representation N H g = 1 := by
  intro g hg
  apply LinearEquiv.ext
  intro t
  have hm : t.val ∈ level N.parameter 1 := by
    rw [level.one]
    exact H.killed t.property
  exact Subtype.ext (fixed (back g) ⟨g,hg,rfl⟩ t.val (level.mono _ (by decide) hm))

include fixed in
theorem strict_image (w : usable N H T odd θ s W)
    (fresh : v ∉ s) (uniq : Set.InjOn (MRField.Ambient.site F) (insert v s : Finset Marked))
    (hv : Good A p v.1) (cycl : ∀ g ∈ decompAt B v.2, ECPoints.Global.tateLine B p g = 1)
    {σ : G} (fr : IsGeoFrob σ.val (resCard B v.2))
    {y : GK B → CoeffDual N H} (hy : y ∈ W) (read : y (π₁ σ⁻¹) ≠ 0)
    (i : G) (hi : i.val ∈ inertia v.1.val) (label : θ v (back (π₁ i)) = γ) :
    ¬ MRField.Ambient.cut N H θ v ≤ seen F v (space N H θ (insert v s)) := by
  have sur : Surjective N.parameter := N.param_surj (delta_surj p a A)
  have reach (t : H.H) :
      ∃ f ∈ MRField.Ambient.cut N H θ v, f (Transport.restrictAt F v i) = t.val :=
    Transport.onto_cut N H U (θ v) sur fixed _ label _ t.property
  intro incl
  exact Transport.missed p H.H (neutral N).action (stable N H) (Good A p) s
    (space N H θ (insert v s)) (MRField.Ambient.cut N H θ) T v w fresh uniq hv hv.2
    (split_first N H v fixed) cycl fr hy read i hi reach
    (fun _ hz => hz.1) (fun _ hz => hz.2.1)
    (fun _ hz u hu => hz.2.2.1 u (Finset.mem_insert_of_mem hu))
    (fun _ hz => hz.2.2.2) (fun _ hf => incl hf)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.split_first
#print axioms MRScout.Residual.Blocks.strict_image
