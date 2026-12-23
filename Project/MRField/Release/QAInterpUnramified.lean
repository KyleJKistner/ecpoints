import MRField.Release.QAInterpAtMarks

/-! Exact quietness on every prolongation outside the support of a
proper face, the old faces and the full set of options. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

variable {T : Cut (matrixGrid F j ht Y) u v side ρ z shift j J'}
  {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    (reserve : bad A p ⊆ s.S)
    {sub : P →ₗ[Coeff.O p t] V} (inj : Function.Injective sub)
    {ρ' : SAV.GK k →* Module.End (Coeff.O p t) P}
variable {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
  (R : T.Realizes sub ρ' h₀ Z)
open MRChecks.Interpolation
local notation "φ" => atVertex G₀ u v side
local notation "S₀" => faceSites F Y u v ∅
local notation "K₀" => Arch.number k

theorem sites_mono {H B : Finset (Fin l)} (le : H ⊆ B) : S₀ H ⊆ S₀ B := by
  rintro w (hw | ⟨S,hs,i,he⟩)
  · exact .inl hw
  exact .inr ⟨S,hs.trans le,i,he⟩

include R onT reserve inj in
theorem Realizes.quiet (H : Finset (Fin l)) (hh : H ⊂ D) :
    QACorner.Quiet (S₀ H) (fun g => Z.raw g H) := by
  intro ℓ hℓ ι hw g hg
  exact R.all_inertia onT H reserve inj hh (q := ⟨ℓ,hℓ.out⟩) ι hw
    (resK K₀ ι g) ⟨g,hg,rfl⟩

include R onT reserve inj in
theorem Realizes.eval_quiet (H : Finset (Fin l)) (hh : H ⊂ D) :
    QACorner.Quiet (S₀ H) (fun g => eval π (Z.raw g) H) := by
  intro ℓ hℓ ι hw g hg
  apply sum_eq_zero
  intro B hb
  have sub := mem_powerset.mp hb
  have e := R.quiet onT reserve inj B (Finset.ssubset_of_subset_of_ssubset sub hh)
    ι (fun h => hw (sites_mono sub h)) g hg
  change Z.raw _ B = 0 at e
  rw [e,smul_zero]

include R onT reserve inj in
theorem Realizes.old_unramified : QACorner.UnramifiedOld (S₀ J') Z := by
  intro ℓ hℓ ι hw g hg
  apply QACorner.Facets.OldSilent.of_zero
  intro H hh
  have e := R.eval_quiet onT reserve inj H
    (Finset.ssubset_of_subset_of_ssubset hh (ssubset_insert T.out))
    ι (fun h => hw (sites_mono hh h)) g hg
  change eval π (Z.raw _) H = 0 at e
  rw [e]
  exact Submodule.zero_mem _

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (hw : finPlace (Arch.number k) ι ∉ faceSites F Y u v ∅ (insert j J'))
local notation "τ" => QACorner.localMap (k := k) ι

include R onT reserve inj hw in
theorem Realizes.unused : QACorner.Projection.Unused ι Z
    (QAInterp.vanish (Coeff.O p t) P (inertiaSet k ι)) := by
  refine ⟨⟨vanish_sat Z.regular _,?_⟩,vanish_inertial ι⟩
  intro H hh g hg
  rw [Z.eval_at]
  have sub := (Finset.ssubset_iff_subset_ne.mp hh).1
  exact R.eval_quiet onT reserve inj H hh ι (fun h => hw (sites_mono sub h)) g hg

include hw in
theorem unused_action (H : Finset (Fin l)) (hh : H ⊆ D)
    (g : localGal K₀ ι) (hg : g ∈ inertiaSet k ι) : φ H (τ g) = 1 := by
  let w := finPlace K₀ ι
  have hs : w ∉ s.S := fun h => hw (.inl (.inl h))
  refine inertia_all w ((s.safe _ hs).below h) (fun a => φ H a = 1) ?_
    (q := ⟨ℓ,hℓ.out⟩) ι rfl (resK K₀ ι g) ⟨g,hg,rfl⟩
  intro marks a ha
  refine signed_one side ((G₀).order _) _ (unramified_group marks _ w
    (outside_ram F _ w (fun h => hw (.inl h)) ?_) a ha)
  intro i e
  exact hw (.inr ⟨H,hh,i,by rwa [empty_union]⟩)

include R hw in
theorem Realizes.unused_slope (i : Fin l) (hi : i ∈ D)
    (g : localGal K₀ ι) (hg : g ∈ inertiaSet k ι) : Z.a (τ g) i = 0 := by
  apply R.slope_zero ∅ i (notMem_empty _)
  exact (unused_action ι hw _ (singleton_subset_iff.mpr hi) g hg).trans
    (unused_action ι hw ∅ (empty_subset _) g hg).symm

end QAInterp.Cut
#print axioms QAInterp.Cut.sites_mono
#print axioms QAInterp.Cut.Realizes.quiet
#print axioms QAInterp.Cut.Realizes.eval_quiet
#print axioms QAInterp.Cut.Realizes.old_unramified
#print axioms QAInterp.Cut.Realizes.unused
#print axioms QAInterp.Cut.unused_action
#print axioms QAInterp.Cut.Realizes.unused_slope
