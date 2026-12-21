import Bridge.ResidualSelmer
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Finiteness with arbitrary conditions at finitely many places

Record a single cocycle at the first cyclotomic level. Uniform
ramification control and Hermite give finitely many recording fields.
For a fixed field the cocycle factors through a finite coset space.
No irreducibility or Sha finiteness is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

namespace ECPoints.Curve.Record
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Function NumberField Module Filter
open Selmer FibreSubgroup
open scoped Topology ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

abbrev oneField (x : Cycle E p) := fieldOf E p (level p 0) (fun _ : Unit => x)

theorem one_fixing (x : Cycle E p) :
    (oneField E p x).fixingSubgroup = (π E p (level p 0) (fun _ : Unit => x)).ker :=
  cut_fixing _ (recording_lc E p _ _ (level_lc p 0))

theorem finite_fibre (K : IntermediateField ℚ QB) [FiniteDimensional ℚ K] :
    {x : Cycle E p | oneField E p x = K}.Finite := by
  let H := K.fixingSubgroup
  have : Finite (GQ ⧸ H) := H.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  let pull (f : GQ ⧸ H → Leaf p) : GQ → Leaf p := fun g => f g
  apply Set.Finite.of_finite_image (f := fun x : Cycle E p => x.val) _
    (fun _ _ _ _ e => Subtype.ext e)
  apply (Set.finite_range pull).subset
  rintro _ ⟨x,hx,rfl⟩
  have eq : H = (π E p (level p 0) (fun _ : Unit => x)).ker := by
    rw [← one_fixing,show oneField E p x = K from hx]
  have cong {g h : GQ} (he : (g : GQ ⧸ H) = h) : x.val g = x.val h := by
    have ht := QuotientGroup.eq.mp he
    rw [eq,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at ht
    exact congrFun ((eq_iff E p (level p 0) (fun _ : Unit => x) g h).mp ht).2 ()
  refine ⟨fun u => x.val u.out,funext fun g => cong ?_⟩
  exact Quotient.out_eq _

theorem finite_cocycles (S : Finset Nat.Primes) :
    {x : Cycle E p | ∀ q ∉ S, UnramClass E p q x}.Finite := by
  classical
  obtain ⟨T,hp,hr⟩ := fixed_support E p
  let U := S ∪ T
  let D := levelD E p 0 (Fintype.card Unit)
  let B := (D.factorial * ∏ r ∈ U, r.val) ^ D
  have hu : p ∈ U := Finset.mem_union_right _ hp
  have ht (q : Nat.Primes) (hq : q ∉ U) :=
    hr q (fun h => hq (Finset.mem_union_right _ h))
  let family (F : {K : IntermediateField ℚ QB // FiniteDimensional ℚ K}) :=
    {x : Cycle E p | oneField E p x = F.val}
  have fin (F : {K : IntermediateField ℚ QB // FiniteDimensional ℚ K}) : (family F).Finite := by
    have := F.property
    exact finite_fibre E p F.val
  apply ((NumberField.finite_of_discr_bdd QB B).biUnion
    (t := family) (fun F _ => fin F)).subset
  intro x hx
  let L := oneField E p x
  have fd : FiniteDimensional ℚ L := (galois E p _ (fun _ : Unit => x) (level_lc p 0)).1
  let _ := NumberField.of_module_finite ℚ L
  have hz (q : Nat.Primes) (hq : q ∉ U) (_ : ¬ q.val ∣ 1) (_ : Unit) :
      UnramClass E p q x := hx q (fun h => hq (Finset.mem_union_left _ h))
  have eq := level_support E p (fun _ : Unit => x) 0 U hu ht 1 hz L le_rfl
  have e : (discr L).natAbs ≤ B := by
    have r := Nat.eq_one_of_dvd_one eq.1
    have bd : (discr L).natAbs ≤ B * (Discriminant.radical U L) ^ D := eq.2
    rwa [r,one_pow,mul_one] at bd
  refine Set.mem_iUnion₂.mpr ⟨⟨L,fd⟩,?_,rfl⟩
  change |discr L| ≤ (B : ℤ)
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr e)

end ECPoints.Curve.Record
#print axioms ECPoints.Curve.Record.finite_cocycles

namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open Selmer FibreSubgroup Module Filter
open scoped Topology ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
local notation "k" => ZMod p

def relaxed (S : Finset Nat.Primes) : Submodule k (residualH1 E p) :=
  ⨅ q, ⨅ (_ : q ∉ S), (unramifiedAt E p q).comap (restrictAt E p q)

theorem mem_relaxed (S : Finset Nat.Primes) (x : residualH1 E p) :
    x ∈ relaxed E p S ↔ ∀ q ∉ S, restrictAt E p q x ∈ unramifiedAt E p q := by
  simp only [relaxed,Submodule.mem_iInf,Submodule.mem_comap]

theorem relaxed_finite (S : Finset Nat.Primes) : Finite (relaxed E p S) := by
  let f := (boundaries (residual E p) (𝓝)).mkQ
  apply Set.finite_coe_iff.mpr
  apply ((Record.finite_cocycles E p S).image f).subset
  intro x hx
  obtain ⟨z,rfl⟩ := (boundaries (residual E p) (𝓝)).mkQ_surjective x
  refine ⟨z,fun q hq => (restrictAt_unramified E p q z).mp ?_,rfl⟩
  exact (mem_relaxed E p S (f z)).mp hx q hq

theorem finite_subspace (U : Submodule k (residualH1 E p))
    (h : ∀ᶠ q in cofinite, ∀ x ∈ U, restrictAt E p q x ∈ unramifiedAt E p q) : Finite U := by
  classical
  let S := (mem_cofinite.mp h).toFinset
  have le : U ≤ relaxed E p S := by
    intro x hx
    apply (mem_relaxed E p S x).mpr
    intro q hq
    by_contra e
    exact hq ((mem_cofinite.mp h).mem_toFinset.mpr fun he => e (he x hx))
  have := relaxed_finite E p S
  exact Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

theorem residualSel_finite : Finite (residualSel E p) := by
  apply finite_subspace
  filter_upwards [kummer_cofinite E,eventually_cofinite_ne p] with q h hne
  intro x hx
  rw [← h p hne]
  exact (mem_residualSel E p x).mp hx q

theorem level_one_finite (hp : 3 ≤ p.val) : Finite ((variety E).Sel ℚ p.val) := by
  have := residualSel_finite E p
  exact Finite.of_equiv _ (archiveSelmer E p hp).toEquiv

end ECPoints.Curve

#print axioms ECPoints.Curve.relaxed_finite
#print axioms ECPoints.Curve.residualSel_finite
#print axioms ECPoints.Curve.level_one_finite
