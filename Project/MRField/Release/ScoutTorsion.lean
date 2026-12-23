import MRField.Release.ScoutAbVar
import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent

/-!
The map used by the analytic Weil pairing gives all torsion.
Its kernel is exactly the integral multiples, and both the transition
maps and all morphisms agree at every finite level.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200
namespace MRScout.Division
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
variable {S : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ} {n : ℕ}

def point (n : ℕ) : G.lattice s →+ G.pt s where
  toFun := divide n
  map_zero' := by simp [divide]
  map_add' x y := by simp [divide, smul_add]

theorem killed (hn : 0 < n) (v : G.lattice s) : n • divide n v = 0 := by
  rw [divide, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  exact mem_lattice.mp v.property

theorem kernel (hn : 0 < n) (v : G.lattice s) :
    divide n v = 0 ↔ ∃ w : G.lattice s, v = n • w := by
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [divide, ← mem_lattice]
  constructor
  · intro h
    exact ⟨⟨_,h⟩,Subtype.ext (by
      change v.val = n • ((n : ℂ)⁻¹ • v.val)
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ nz])⟩
  · rintro ⟨w,rfl⟩
    change (n : ℂ)⁻¹ • (n • w.val) ∈ _
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ nz]
    exact w.property

theorem transition (hn : 0 < n) {d : ℕ} (hd : 0 < d) (v : G.lattice s) :
    d • divide (d*n) v = divide n v := by
  have hz : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [divide, divide, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, Nat.cast_mul, show (d:ℂ) * ((d:ℂ)*n)⁻¹ = (n:ℂ)⁻¹ by field_simp]

variable [ExpTheory]

theorem torsion (h : G.Good) (hn : 0 < n) {x : G.pt s} (hx : n • x = 0) :
    ∃ v : G.lattice s, divide n v = x := by
  obtain ⟨u,rfl⟩ := h.exp_surjective s x
  refine ⟨⟨n • u,mem_lattice.mpr (by rw [map_nsmul,hx])⟩,?_⟩
  change G.exp s ((n : ℂ)⁻¹ • (n • u)) = _
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem functorial (f : G ⟶ H) (n : ℕ) (v : G.lattice s) :
    f.pt s (divide n v) = divide n (f.dZ s v) := by
  rw [divide,divide,pt_exp,map_smul,dZ_val]

open MRScout.Abelian
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  (A : SAV.AbVar K)
local notation "sK" => Sp.pt (algebraMap K ℂ)

theorem complex_points (hn : 0 < n) (x : A.Point ℂ) :
    n • x = 0 ↔ ∃ v : (group A).lattice sK, compare A ℂ (divide n v) = x := by
  obtain ⟨z,rfl⟩ := (compare A ℂ).surjective x
  constructor
  · intro hx
    obtain ⟨v,rfl⟩ := torsion (abVar A).toGood hn (x := z) ((compare A ℂ).injective
      (by rw [map_nsmul,hx,map_zero]))
    exact ⟨_,rfl⟩
  · rintro ⟨v,hv⟩
    rw [← hv, ← map_nsmul,killed hn,map_zero]

omit [ExpTheory] in
theorem lift_points [CharZero L] [IsAlgClosed L] (i : L →ₐ[K] ℂ)
    (hn : 0 < n) {x : A.Point ℂ} (hx : n • x = 0) :
    ∃ y : A.Point L, A.map i y = x := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,rfl⟩ := (compare A ℂ).surjective x
  obtain ⟨y,h⟩ := AGp.exists_map_of_division (n := n) i.toRingHom (base i) z 0
    (by rw [map_zero]; exact (compare A ℂ).injective (by rw [map_nsmul,hx,map_zero]))
  exact ⟨compare A L y,(natural A i y).symm.trans (congrArg _ h)⟩

end MRScout.Division
#print axioms MRScout.Division.point
#print axioms MRScout.Division.killed
#print axioms MRScout.Division.kernel
#print axioms MRScout.Division.transition
#print axioms MRScout.Division.torsion
#print axioms MRScout.Division.functorial
#print axioms MRScout.Division.complex_points
#print axioms MRScout.Division.lift_points
