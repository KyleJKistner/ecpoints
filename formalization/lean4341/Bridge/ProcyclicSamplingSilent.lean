import Bridge.ProcyclicSamplingLabels

/-!
# Counts on the attained silent residual image

Width zero is interpreted on the actual residual action. The count
at p′ order only loses the identity. Positivity is separate from
independence of the radical labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n : ℕ) (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
local notation "S₀" => LinearImage E p n
local notation "L" => residual E p

def Quiet (u : S₀) : Prop := width p (Matrix.toLin' u.val.val) = 0

theorem quiet_iff (g : BaseGal p n) :
    Quiet E p n ((special E p n).rangeRestrict g) ↔ Silent E p g.val := by
  change width p ((L) g.val) = 0 ↔ _
  rw [width,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot',residual_silent_iff]
  simp only [LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]

include hp hi in
theorem quiet_nonempty : Nonempty {u : S₀ // Quiet E p n u} := by
  obtain ⟨g,hg,hs⟩ := silent_derived E p hp hi
  let v : (level p n).ker := ⟨g,MonoidHom.mem_ker.mpr (Scalar.fixes_abelian hg _)⟩
  exact ⟨⟨_,(quiet_iff E p n (toBase p n v)).mpr hs⟩⟩

include hp hi in
theorem quiet_pos : 0 < Nat.card {u : S₀ // Quiet E p n u} := by
  let _ := quiet_nonempty E p n hp hi
  exact Nat.card_pos

include hp hi in
theorem linear_card : Nat.card (LinearImage E p n) = Nat.card (Delta E p) := by
  let r := (special E p n).comp (toBase p n).toMonoidHom
  have hr : (special E p n).range = r.range := by
    ext u
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨v,rfl⟩ := (toBase p n).surjective g
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨toBase p n v,rfl⟩
  have he : r.ker = (restricted E p (level p n)).ker := by
    ext v
    change special E p n (toBase p n v) = 1 ↔ (L).asGroupHom v.val = 1
    rw [← map_one (special E p n),special_iff,Units.ext_iff]
    exact (show (L) v.val = (L) 1 ↔ (L) v.val = 1 by rw [map_one])
  rw [LinearImage,hr,← Subgroup.index_ker,he,Subgroup.index_ker,restricted_odd E p n hp hi]

include hp hi hd in
theorem quiet_prime_to_p (u : S₀) : Quiet E p n u ↔ u ≠ 1 := by
  obtain ⟨g,rfl⟩ := (special E p n).rangeRestrict_surjective u
  have ht : cycl₁ p g.val = 1 :=
    MonoidHom.mem_ker.mp (level_ker p n ((toBase p n).symm g).property)
  rw [quiet_iff,coprime_silent_iff E p hp hi hd g.val ht,ne_eq,Subtype.ext_iff]
  change _ ↔ ¬ special E p n g = 1
  rw [← map_one (special E p n),special_iff,show (1 : BaseGal p n).val = 1 from rfl,
    map_one,residual_one_iff]
  push Not
  rfl

include hp hi hd in
theorem quiet_card :
    Nat.card {u : S₀ // Quiet E p n u} = Nat.card (Delta E p) - 1 := by
  let _ : Fintype (LinearImage E p n) := Fintype.ofFinite _
  let _ : Unique {u : S₀ // u = 1} := ⟨⟨⟨1,rfl⟩⟩,fun u => Subtype.ext u.property⟩
  have h₁ : Fintype.card {u : S₀ // u = 1} = 1 := Fintype.card_unique
  rw [← linear_card E p n hp hi,
    Nat.card_congr (Equiv.subtypeEquivRight (quiet_prime_to_p E p n hp hi hd)),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun u : S₀ => u = 1),h₁]

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.quiet_iff
#print axioms ECPoints.Curve.Sampling.quiet_nonempty
#print axioms ECPoints.Curve.Sampling.quiet_pos
#print axioms ECPoints.Curve.Sampling.linear_card
#print axioms ECPoints.Curve.Sampling.quiet_prime_to_p
#print axioms ECPoints.Curve.Sampling.quiet_card
