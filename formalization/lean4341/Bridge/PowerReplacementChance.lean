import Bridge.PowerReplacementConditional
import Bridge.ProcyclicSamplingProduct

/-!
# Exact pattern law under independent uniform labels

Keep any weights and events on the full prime and direction row.
The effectiveness pattern is independent of that row and has the
prescribed product law. Endpoint cases with probability one are
included.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

abbrev Labels (p : Nat.Primes) (d m : ℕ) := Fin m → Sampling.Cyclic p (d+1)
abbrev Directions := ∀ i, Choice.Direction p d (A.panel i).n
abbrev Core := A.PrimeRow × A.Directions

def core (x : A.Raw) : A.Core := (fun i => (x i).1,fun i => (x i).2.1)

def separate : A.Raw ≃ A.Core × Labels p d m where
  toFun x := (A.core x,A.labels x)
  invFun y i := (y.1.1 i,y.1.2 i,y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def resampled (w : A.Core → ℚ) := (Resample.product (Labels p d m) w) ∘ A.separate

theorem independent (w : A.Core → ℚ) (P : A.Core → Prop) (H : Labels p d m → Prop) :
    mass (A.resampled w) (fun x => P (A.core x) ∧ H (A.labels x)) = mass w P * rate H := by
  let R := Labels p d m
  have changeVars :
      mass (A.resampled w) (fun x => P (A.core x) ∧ H (A.labels x)) =
      mass (Resample.product R w) (fun y => P y.1 ∧ H y.2) := by
    unfold mass
    exact Fintype.sum_equiv A.separate _ _ fun _ => rfl
  rw [changeVars,mass,mass,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x
  · simp only [h,true_and,ite_true,Resample.product]
    have eq := scale (fun _ : R => w x / Fintype.card R) H _ (fun _ => rfl)
    have hn : (Fintype.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← mul_div_assoc,mul_div_cancel_left₀ _ hn] at eq
    exact eq
  · simp [h]

variable (s : Finset (Fin m))

def flag (i : Fin m) : Option Bool := some (decide (i ∈ s))

def profile (z : Labels p d m) : Prop :=
  ∀ i, Sampling.Request p (d+1) ((A.panel i).n+1) (flag s i) (z i)

def probability : ℚ :=
  ∏ i, Sampling.chance p (d+1) ((A.panel i).n+1) (flag s i)

theorem profile_iff (x : A.Raw) : A.mask x = s ↔ A.profile s (A.labels x) := by
  rw [Finset.ext_iff]
  apply forall_congr'
  intro i
  rw [A.mem_mask]
  by_cases hi : i ∈ s <;> simp [flag,hi,Sampling.Request,Panel.succeeds,labels]

theorem profile_rate : rate (A.profile s) = A.probability s := by
  let e : {z // A.profile s z} ≃
      (∀ i, {c : Sampling.Cyclic p (d+1) //
        Sampling.Request p (d+1) ((A.panel i).n+1) (flag s i) c}) :=
    Equiv.subtypePiEquivPi
  unfold rate probability
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_congr e,
    Nat.card_pi,Labels,Nat.card_pi,Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := Nat.succ_le_succ (A.panel i).le
  rw [Sampling.request_card p _ _ h,Sampling.cyclic_card,Sampling.chance_eq p _ _ h,
    Nat.cast_pow]

theorem mask_law (w : A.Core → ℚ) (P : A.Core → Prop) :
    mass (A.resampled w) (fun x => P (A.core x) ∧ A.mask x = s) =
      mass w P * A.probability s := by
  simp only [A.profile_iff s]
  rw [A.independent w P (A.profile s),A.profile_rate]

theorem mask_mass (w : A.Core → ℚ) :
    mass (A.resampled w) (fun x => A.mask x = s) =
      (∑ y, w y) * A.probability s := by
  have ht : mass w (fun _ => True) = ∑ y, w y := by simp [mass]
  simpa only [true_and,ht] using A.mask_law s w (fun _ => True)

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.independent
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.profile_rate
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.mask_law
