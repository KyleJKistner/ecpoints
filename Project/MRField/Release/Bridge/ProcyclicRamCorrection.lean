import MRField.Release.Bridge.ProcyclicRamLocal

/-!
# Simultaneous correction on the ramification kernel

Only the local cocycles at one embedding per omitted place are needed.
They may be unrelated away from inertia. The output is a cochain on GK
whose restriction to the ramification kernel is a continuous, equivariant
homomorphism. Its differential vanishes if either argument is in the
kernel. There is no class-number condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Selmer.Bar
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
  (b : ∀ v : FinPlace K, v ∉ S → localGal K (pointAt v) → ZMod p)
  (fin : {v | ∃ (hv : v ∉ S) (g : localGal K (pointAt v)),
    g.val ∈ inertia v.resPrime.val ∧ b v hv g ≠ 0}.Finite)
  (hb : ∀ v hv, LC₁ (𝓝) (b v hv) ∧
    s1 ((tateLine K p).comp (resK K (pointAt v))) (b v hv) = 0)

include away fin hb

/-- One divisor works for the entire family, independently of the
choice of realizing radical. -/
theorem ram_divisor :
    ∃ D : FinPlace K → ℤ, {v | D v ≠ 0}.Finite ∧
      ∀ (R : DivisorRoot p D) v hv (g : localGal K (pointAt v)),
        g.val ∈ inertia v.resPrime.val → R.eta (resK K (pointAt v) g) = b v hv g := by
  classical
  have at_place (v : FinPlace K) :
      ∃ n : ℤ, (n ≠ 0 → ∃ (hv : v ∉ S) (g : localGal K (pointAt v)),
        g.val ∈ inertia v.resPrime.val ∧ b v hv g ≠ 0) ∧
        ∀ (D : FinPlace K → ℤ) (R : DivisorRoot p D), D v = n →
          ∀ hv (g : localGal K (pointAt v)), g.val ∈ inertia v.resPrime.val →
            R.eta (resK K (pointAt v) g) = b v hv g := by
    by_cases hv : v ∈ S
    · exact ⟨0,fun h => (h rfl).elim,fun _ _ _ h => (h hv).elim⟩
    have hp : finPlace K (pointAt v) ∉ S := by rwa [finPlace_pointAt]
    by_cases h : ∃ g : localGal K (pointAt v), g.val ∈ inertia v.resPrime.val ∧ b v hv g ≠ 0
    · obtain ⟨n,hn⟩ := ram_target away (pointAt v) hp (hb v hv).1 (hb v hv).2
      exact ⟨n,fun _ => ⟨hv,h⟩,fun D R hd _ => hn D R (by rwa [finPlace_pointAt])⟩
    · push Not at h
      refine ⟨0,fun e => (e rfl).elim,fun D R hd _ g hi => ?_⟩
      exact (R.eta_zero away (pointAt v) hp (by rwa [finPlace_pointAt]) g hi).trans (h g hi).symm
  choose D hD using at_place
  exact ⟨D,fin.subset (fun v h => (hD v).1 h),fun R v => (hD v).2 D R rfl⟩

/-- The two mixed product laws imply conjugation equivariance on the
kernel and allow the differential to descend. No global cocycle is
asserted, since the class group can obstruct such a lift. -/
theorem ram_correction :
    ∃ f : GK K → ZMod p, LC₁ (𝓝) f ∧ f 1 = 0 ∧
      (∀ i ∈ ramKernel S, ∀ g, f (i*g) = f g + f i) ∧
      (∀ g i, i ∈ ramKernel S → f (g*i) = tateLine K p g * f i + f g) ∧
      ∀ v hv (g : localGal K (pointAt v)), g.val ∈ inertia v.resPrime.val →
        f (resK K (pointAt v) g) = b v hv g := by
  obtain ⟨D,hD,h⟩ := ram_divisor S away b fin hb
  obtain ⟨R⟩ := DivisorRoot.exists_of_finite p D hD
  exact ⟨R.eta,R.eta_lc,R.eta_one,fun _ hi => R.eta_left away hi,
    fun g _ hi => R.eta_right away g hi,h R⟩

/-- A version for the actual character on the normal subgroup. -/
theorem ram_hom :
    ∃ f : ramKernel S →* Multiplicative (ZMod p), LC₁ (𝓝) f ∧
      (∀ (g : GK K) (i j : ramKernel S), j.val = g*i.val*g⁻¹ →
        (f j).toAdd = tateLine K p g * (f i).toAdd) ∧
      ∀ v hv (g : localGal K (pointAt v)), g.val ∈ inertia v.resPrime.val →
        ∀ i : ramKernel S, i.val = resK K (pointAt v) g → (f i).toAdd = b v hv g := by
  obtain ⟨D,hD,h⟩ := ram_divisor S away b fin hb
  obtain ⟨R⟩ := DivisorRoot.exists_of_finite p D hD
  refine ⟨R.character away,R.character_lc away,fun g i j hj => ?_,fun v hv g hi i e => ?_⟩
  · exact (congrArg R.eta hj).trans (R.eta_conj away g i.property)
  · exact (congrArg R.eta e).trans (h R v hv g hi)

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.ram_correction
#print axioms ECPoints.Global.Procyclic.ram_hom
