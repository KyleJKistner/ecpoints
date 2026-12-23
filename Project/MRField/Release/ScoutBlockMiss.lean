import MRField.Release.ScoutBlockEstimate
import MRField.Release.ScoutSplitSave

/-!
# Strict failure of localization in the additive-group model

Once all displayed local values can be prescribed at a chosen inertia
element, one nonzero Frobenius reading forces a strict inclusion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual.Transport
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField Function Filter Topology Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    {M : Type} [AddCommGroup M] (H : AddSubgroup M) [Module (ZMod p) H]
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)
local notation "id₀" => MonoidHom.id (GK B)

variable (ρ : DiscreteAction (SAV.GK F) M)
    (stable : ∀ g : SAV.GK F, ∀ x ∈ H, ρ.act g x ∈ H)

variable (good : Nat.Primes → Prop) (J : Finset Point)
  (P : AddSubgroup (SAV.GK F → M))
  (L : ∀ v : Point, AddSubgroup (region F v → M))

variable (N : Subgroup (GK (Arch.number F)))

    {odd : 2 < p} {W : Submodule (ZMod p) (GK (Arch.number F) → Dual (ZMod p) H)}
    (v : Point)

local notation "A" => action p H ρ stable
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)

theorem missed (w : tests p H ρ stable good J L N odd W)
    (fresh : v ∉ J) (uniq : Set.InjOn (site B) (insert v J : Finset Point))
    (at_good : good v.1) (away : ¬v.1.val ∣ p)
    (split : ∀ g ∈ decompAt B v.2, A g = 1)
    (cycl : ∀ g ∈ decompAt B v.2, ECPoints.Global.tateLine B p g = 1)
    {σ : G} (fr : IsGeoFrob σ.val (resCard B v.2))
    {y : GK B → Dual k H} (hy : y ∈ W) (read : y (π₁ σ⁻¹) ≠ 0)
    (i : G) (hi : i.val ∈ inertia v.1.val)
    (full : ∀ t : H, ∃ f ∈ L v, f (restrictAt F v i) = t.val)
    (cross : P ≤ ρ.cycles) (values : ∀ z ∈ P, ∀ g, z g ∈ H)
    (imposed : ∀ z ∈ P, ∀ u ∈ J, (fun g : region F u => z g.val) ∈ L u)
    (out : outside good (insert v J) P) :
    ¬∀ f ∈ L v, ∃ z ∈ P, (fun g : region F v => z g.val) = f := by
  intro onto
  apply read
  apply LinearMap.ext
  intro t
  obtain ⟨f,hf,eq⟩ := full t
  obtain ⟨z,hz,ez⟩ := onto f hf
  let x : GK B → H := fun g => ⟨z (back g),values z hz _⟩
  have hx : x ∈ global_space p H P := ⟨z,hz,fun _ => rfl⟩
  have hv : site B v ∉ exceptPlaces F good := by
    intro bad
    change ¬good (finPlace B v.2).resPrime at bad
    have er : (finPlace B v.2).resPrime = v.1 := Subtype.ext (resPrime_finPlace B v.2)
    exact bad (er.symm ▸ at_good)
  have vanish := saves A w v split cycl fresh hv uniq away fr
    (gives_primal p H ρ stable P cross hx)
    (fun u => global_to_local p H u.val P (L u.val)
      (fun r hr => imposed r hr u.val u.property) hx)
    (quiet_global p H good _ P out hx) hy i hi
  have e : x (π₁ i) = t :=
    Subtype.ext ((congrFun ez (restrictAt F v i)).trans eq)
  rw [e] at vanish
  exact vanish

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.missed
