import Bridge.IntegralWitness
import Selmer.SwitchSubstitution

/-!
# One integral group-ring matrix

Limits are taken before character evaluation. Skew symmetry passes
to the limit from the arbitrarily deep congruences. No division by
two or compatibility between the input matrices is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace ECPoints.Global.Adic
open Function Filter Module Selmer Selmer.KummerPreimage Selmer.Duality
open Selmer.SwitchRing Selmer.Normalize Matrix
open scoped Classical

variable {J κ G : Type} [CommRing J] [StarRing J] [Field κ]
  [CommGroup G] [Fintype G] [DecidableEq G] {p : ℕ} (C : Cyclo.Data J κ p)
  {I : Type} [Fintype I]
local notation "U" => (hyperfilter ℕ : Filter ℕ)
local notation "R" => GroupRing J G

omit [Fintype I] in
theorem reduce_iff (Y Z : Matrix I I (GroupRing J G)) (k : ℕ) :
    Y.map (coeffMap G (C.fJ k)) = Z.map (coeffMap G (C.fJ k)) ↔
      ∀ i j g, C.fJ k (coeff (Y i j) g) = C.fJ k (coeff (Z i j) g) :=
  ⟨fun h i j g => congrArg (fun M : Matrix I I (GroupRing (C.R k) G) => coeff (M i j) g) h,
    fun h => Matrix.ext fun i j => SwitchRing.ext (h i j)⟩

omit [Fintype I] in
theorem lift_group (k : ℕ) (A : Matrix I I (GroupRing (C.R k) G)) :
    ∃ Y : Matrix I I (R), Y.map (coeffMap G (C.fJ k)) = A := by
  choose y hy using fun i j g => C.onto k (coeff (A i j) g)
  exact ⟨Matrix.of y,Matrix.ext fun i j => SwitchRing.ext (hy i j)⟩

omit [Fintype I] in
theorem lower_group {Y Z : Matrix I I (GroupRing J G)} {k m : ℕ} (le : k ≤ m)
    (h : Y.map (coeffMap G (C.fJ m)) = Z.map (coeffMap G (C.fJ m))) :
    Y.map (coeffMap G (C.fJ k)) = Z.map (coeffMap G (C.fJ k)) := by
  apply (reduce_iff C _ _ k).mpr
  intro i j g
  rw [← scalar_eq]
  exact reduce_mono C.π le ((scalar_eq C _ _ m).mpr ((reduce_iff C _ _ m).mp h i j g))

omit [Fintype I] in
theorem skew_reduce (Y : Matrix I I (GroupRing J G)) (m : ℕ) :
    Yᴴ.map (coeffMap G (C.fJ m)) = (Y.map (coeffMap G (C.fJ m)))ᴴ := by
  ext i j g
  exact C.starf m (coeff (Y j i) g⁻¹)

def Approximates (A : ∀ n : ℕ, Matrix I I (GroupRing (C.R (n+1)) G))
    (Δ : Matrix I I (GroupRing J G)) : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (Z : Matrix I I (GroupRing J G)), k ≤ n+1 ∧
    Z.map (coeffMap G (C.fJ k)) = Δ.map (coeffMap G (C.fJ k)) ∧
    Z.map (coeffMap G (C.fJ (n+1))) = A n

variable (A : ∀ n : ℕ, Matrix I I (GroupRing (C.R (n+1)) G))

theorem approximate [Finite κ] (c : Complete C.π) :
    ∃ Δ, Approximates C A Δ := by
  choose Z hZ using fun n => lift_group C (n+1) (A n)
  choose x hx using fun i j g => limits C c (fun n => coeff (Z n i j) g)
  refine ⟨Matrix.of x,fun k => ?_⟩
  have h : ∀ᶠ n in U, ∀ i j g, C.fJ k (coeff (Z n i j) g) = C.fJ k (x i j g) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun g =>
      (hx i j g k).mono fun _ e => (scalar_eq C _ _ k).mp e
  obtain ⟨n,he,lt⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact ⟨n,Z n,lt.trans (Nat.le_succ _),(reduce_iff C _ _ k).mpr he,hZ n⟩

variable {A C} {Δ : Matrix I I (GroupRing J G)}

omit [Fintype I] in
theorem Approximates.skew (h : Approximates C A Δ) (sk : ∀ n, (A n)ᴴ = -(A n)) :
    Δᴴ = -Δ := by
  have step (k : ℕ) : Δᴴ.map (coeffMap G (C.fJ k)) = (-Δ).map (coeffMap G (C.fJ k)) := by
    obtain ⟨n,Z,le,lo,hi⟩ := h k
    have z : Zᴴ.map (coeffMap G (C.fJ (n+1))) = (-Z).map (coeffMap G (C.fJ (n+1))) := by
      rw [skew_reduce,Matrix.map_neg _ (map_neg _),hi,sk]
    have e := lower_group C le z
    rw [skew_reduce,Matrix.map_neg _ (map_neg _),lo] at e
    rwa [skew_reduce,Matrix.map_neg _ (map_neg _)]
  apply Matrix.ext
  intro i j
  apply SwitchRing.ext
  intro g
  exact (separated C).eq _ _ fun k =>
    (scalar_eq C _ _ k).mpr ((reduce_iff C _ _ k).mp (step k) i j g)

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.approximate
#print axioms ECPoints.Global.Adic.Approximates.skew
