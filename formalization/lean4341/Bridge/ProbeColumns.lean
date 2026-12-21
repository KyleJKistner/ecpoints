import Bridge.Restriction
import HalfLocal

/-!
# Local pairing tests from scalar restriction probes

The arithmetic inputs are a separating list for scalar characters in
each of two subgroups and the projection formula for the corresponding
columns. These imply injectivity and give dual columns in the span of
the input list for any prescribed positive rows.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ECPoints.Probe
open Selmer Primitive ResidualRows FibreSubgroup Module
open Selmer.ArithDual.Audit
open scoped Topology Classical

variable {G W : Type*} [Group G] [AddCommGroup W] {p : ℕ} [Fact p.Prime]
  [Module (ZMod p) W] {L : G →* Module.End (ZMod p) W}
local notation "k" => ZMod p
local notation "V" => (ZMod p × ZMod p)

/-- The two archive definitions use opposite orientations of the
coboundary equality. The cocycle itself is unchanged. -/
def cohomology (L : G →* Module.End (ZMod p) W) (N : G → Filter G) :
    PlaceH1 L N →ₗ[k] H1 L N :=
  (placeBoundaries L N).liftQ ((boundaries L N).mkQ.comp
    (show placeCycles L N →ₗ[k] cycles L N from
      ⟨⟨fun z => ⟨z.val,z.property⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩)) (by
        rintro z ⟨w,hw⟩
        exact (class_zero _).mpr ⟨w,hw.symm⟩)

theorem cohomology_injective (N : G → Filter G) : Function.Injective (cohomology L N) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨z,rfl⟩ := (placeBoundaries L N).mkQ_surjective c
  let t : cycles L N := ⟨z.val,z.property⟩
  obtain ⟨w,hw⟩ := (class_zero t).mp hc
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,hw.symm⟩

namespace Frame
variable [TopologicalSpace G] (F : Frame L)

theorem scalar_lc (v : V) (c : H1 L (𝓝)) : LC₁ (𝓝) (F.readings (𝓝) v c) := by
  obtain ⟨z,rfl⟩ := (boundaries L (𝓝)).mkQ_surjective c
  intro g
  have hz : LC₁ (𝓝) z.val := z.property.1
  have ht : Filter.Tendsto (fun s : subgroup F.ρ v => s.val) (𝓝 g) (𝓝 g.val) :=
    continuous_subtype_val.continuousAt
  exact (ht.eventually (hz g.val)).mono fun h hh =>
    congrArg (fun w => bracket (F.b w) v) hh

variable (B : PlaceH1 L (𝓝) →ₗ[ZMod p] PlaceH1 L (𝓝) →ₗ[ZMod p] ZMod p)

/-- For a local field the uᵢ can be lifts of reciprocity images of
generators modulo p-th powers, and yᵢ corestricted Kummer classes.
Only evaluations of additive characters matter. -/
structure Columns (F : Frame L)
    (B : PlaceH1 L (𝓝) →ₗ[k] PlaceH1 L (𝓝) →ₗ[k] k) (v : V) (ι : Type*) where
  u : ι → subgroup F.ρ v
  y : ι → PlaceH1 L (𝓝)
  separate : ∀ d : subgroup F.ρ v → k, LC₁ (𝓝) d → (∀ g h, d (g*h) = d g + d h) →
    (∀ i, d (u i) = 0) → d = 0
  formula : ∀ c i, B c (y i) = F.scalar (𝓝) v (u i) (cohomology L (𝓝) c)

variable {F B} {e f : ZMod p × ZMod p} {ι κ : Type*}

theorem Columns.zero (X : Columns F B e ι) (c : PlaceH1 L (𝓝))
    (hx : ∀ i : ι, B c (X.y i) = 0) :
    F.readings (𝓝) e (cohomology L (𝓝) c) = 0 :=
  X.separate _ (F.scalar_lc _ _) (fun g h => F.scalar_mul _ _ g h _)
    (fun i => (X.formula c i).symm.trans (hx i))

def span (X : Columns F B e ι) (Y : Columns F B f κ) : Submodule k (PlaceH1 L (𝓝)) :=
  Submodule.span k (Set.range X.y ∪ Set.range Y.y)

theorem detection (joint : Function.Injective ((F.readings (𝓝) e).prod (F.readings (𝓝) f)))
    (X : Columns F B e ι) (Y : Columns F B f κ) :
    Function.Injective (B.flip.domRestrict (span X Y)).flip := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  have hz (w) (hw : w ∈ span X Y) : B c w = 0 :=
    LinearMap.congr_fun hc ⟨w,hw⟩
  apply cohomology_injective (𝓝)
  apply joint
  rw [map_zero,map_zero]
  exact Prod.ext
    (X.zero c fun i => hz _ (Submodule.subset_span (Or.inl ⟨i,rfl⟩)))
    (Y.zero c fun i => hz _ (Submodule.subset_span (Or.inr ⟨i,rfl⟩)))

theorem injective (joint : Function.Injective ((F.readings (𝓝) e).prod (F.readings (𝓝) f)))
    (X : Columns F B e ι) (Y : Columns F B f κ) : Function.Injective B := by
  intro x y h
  apply detection joint X Y
  exact LinearMap.ext fun w => LinearMap.congr_fun h w.val

theorem witnesses [FiniteDimensional k (PlaceH1 L (𝓝))]
    (joint : Function.Injective ((F.readings (𝓝) e).prod (F.readings (𝓝) f)))
    (X : Columns F B e ι) (Y : Columns F B f κ) {U : Submodule k (PlaceH1 L (𝓝))}
    {δ : Type*} [DecidableEq δ] (b : Basis δ k U) :
    ∃ w : δ → span X Y, ∀ i j, B (b i).val (w j).val = if i=j then 1 else 0 := by
  let D := (B.flip.domRestrict (span X Y)).flip
  have hi : Function.Injective (D.domRestrict U) :=
    fun _ _ h => Subtype.ext (detection joint X Y h)
  choose w hw using fun j => right_witness _ hi (b.coord j)
  refine ⟨w,fun i j => ?_⟩
  change (D.domRestrict U).flip (w j) (b i) = _
  rw [hw,Basis.coord_apply,Basis.repr_self_apply]

end Frame
end ECPoints.Probe
#print axioms ECPoints.Probe.Frame.detection
#print axioms ECPoints.Probe.Frame.witnesses
