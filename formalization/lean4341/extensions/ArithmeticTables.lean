import CompactEquivalence
import Selmer.ArithDual

/-!
# The two original duality inputs together are equivalent to three finite tables

All assumptions other than the two injectivities are available at the
corresponding point of Frame.Arithmetic.Presentations.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
noncomputable section
namespace Selmer.ArithDual.Audit
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ScalarRealization ScalarRealization.Compact Subcomplex ContinuousTail Module
universe u
variable {k W : Type u} {Γ S : Type*} [Field k] [Group Γ] [Fintype S]
  [AddCommGroup W] [Module k W] {N : Γ → Filter Γ} {A : Sites Γ S}
  {O : ∀ v, A.D v → Filter (A.D v)} {L : Γ →* Module.End k W}
  {χ : Γ →* k} (G : Diagram A L N O)
  [StarRing k] [TrivialStar k] {f : Translation.Form k W}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (H : Conditions χ N) (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)

def Tables : Prop :=
  (∀ v, LocalTable (f := f) (χ := χ.comp (A.loc v)) (fun g => sim (A.loc v g))
    (G.action v) (K v) (I v)) ∧
  ImageTable G sim (Data.ofLocal A H K G.loc I recip).base_descends ∧
  DefectTable G sim (Data.ofLocal A H K G.loc I recip).base_descends

theorem tables_iff [Finite k]
    [FiniteDimensional k (PlaceH1 L N)] [FiniteDimensional k (H2 G)]
    [∀ v, FiniteDimensional k (HAt A L O v)]
    [∀ v, FiniteDimensional k (LocalH2 G v)]
    (glcd : CD k N)
    (ex : Exact H K G.loc I) (hi : ∀ v, Function.Injective (I v))
    (e : S → ℕ)
    (glEuler : finrank k (PlaceH1 L N) = finrank k (H2 G) + ∑ v, e v)
    (locEuler : ∀ v, finrank k (HAt A L O v) = 2 * (finrank k (LocalH2 G v) + e v)) :
    Tables G sim H K I recip ↔
      (∀ v, Function.Injective (localCup (G.action v) (K v)
        (f := f) (fun g => sim (A.loc v g)))) ∧ Function.Injective (compactCup G sim) := by
  letI : FiniteDimensional k (LocalH1 A L O) := finite_of_places A L O
  let σ := Data.ofLocal A H K G.loc I recip
  have detect : ∀ z ∈ Z A χ N O, σ.base z = 0 → z ∈ B A χ N O :=
    fun _ => scalar_kernel H K G.loc I recip (scalar_CD H glcd) ex
  have hloc : finrank k (LocalH1 A L O) = 2 * (finrank k (∀ v, LocalH2 G v) + ∑ v, e v) := by
    letI : ∀ v, Free k (HAt A L O v) := fun _ => by infer_instance
    letI : ∀ v, Free k (LocalH2 G v) := fun _ => by infer_instance
    rw [(localEquiv A L O).finrank_eq,finrank_pi_fintype,finrank_pi_fintype,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => locEuler v)
  have loc (v : S) := local_iff (f := f) (χ := χ.comp (A.loc v))
    (fun g => sim (A.loc v g)) (G.action v) (K v) (I v) (hi v)
  have both (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := f) (fun g => sim (A.loc v g)))) :
      Function.Injective (compactCup G sim) ↔
        ImageTable G sim σ.base_descends ∧ DefectTable G sim σ.base_descends := by
    have tate : Function.Injective (localAdjoint G.action σ.base_descends sim) :=
      (adjoint_injective_iff G.action σ.base_descends sim).mpr
        (nondegenerate_of_places f σ (placeDual H sim G K I recip hi dual))
    exact compact_iff G sim σ.base_descends tate detect (by omega)
  constructor
  · rintro ⟨u,r⟩
    have h := fun v => (loc v).mpr (u v)
    exact ⟨h,(both h).mpr r⟩
  · rintro ⟨u,r⟩
    exact ⟨fun v => (loc v).mp (u v),(both u).mp r⟩

end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.tables_iff
