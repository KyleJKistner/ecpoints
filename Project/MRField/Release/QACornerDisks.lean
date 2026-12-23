import MRField.Release.QACornerResidues
import OAI.NumberTheory.ShaAV.Metric.Aff

/-! # Torsion fixed by a Frobenius lift on a standard model

Use one peak index and the residues of the corresponding affine
coordinates. At a place of slack one, torsion of order prime to the
residue characteristic is separated by these data, uniformly in order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6900
namespace QACorner.Good
open SAV MRField.Ambient OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.ShaFiniteness
open scoped Classical
variable {r : Nat.Primes} (e : Pad r) {g : GQp r.val} {q : ℕ} (hg : IsGeoFrob g q)
    (X : AV) [MetricKit] [X.Standard] [X.Algebraic]
local notation "w" => World.fin e
local notation "aut" => move e g
local notation "R" => res (Qpbar r.val)
local notation "F" => {u : R // u^q = u}

include hg in
theorem finite_disks {p : ℕ} (away : ¬ r.val ∣ p) (hq : 1 < q)
    (slack : X.slack w = 1) (st : X.Stable aut)
    {B : Type} (f : B → X) (inj : Function.Injective f)
    (rat : ∀ y, X.Rat (padAlg e) (f y))
    (fix : ∀ y, X.act aut (f y) = f y)
    (kill : ∀ y, ∃ n : ℕ, p^n • f y = 0) : Finite B := by
  haveI : Finite F := (finiteRoots R hq).to_subtype
  choose i hi using fun x => X.exists_peak w (f x)
  let coord (x : B) (j : X.ι) : Disk e g :=
    ⟨X.aff (f x) (i x) j,div_mem (rat x j) (rat x (i x)),(hi x).aff_le j,by
      unfold PV.aff
      rw [map_div₀,← st.toStable.coord_act,← st.toStable.coord_act,fix]⟩
  let tag (x : B) : X.ι × (X.ι → F) := (i x,fun j => (coord x j).reduce hg)
  refine Finite.of_injective tag ?_
  intro x y eq
  apply inj
  have hidx : i x = i y := congrArg Prod.fst eq
  have hres : ∀ j, (coord x j).reduce hg = (coord y j).reduce hg :=
    fun j => congrFun (congrArg Prod.snd eq) j
  obtain ⟨m,hx⟩ := kill x
  obtain ⟨n,hy⟩ := kill y
  have unit : (w).v (p^(m+n) : ℕ) = 1 :=
    (World.v_nat_unit e _).mpr fun d => away (r.property.dvd_of_dvd_pow d)
  apply X.eq_of_nsmul_eq slack unit
  · calc
      p^(m+n) • f x = 0 := by rw [add_comm,pow_add,mul_smul,hx,smul_zero]
      _ = p^(m+n) • f y := by rw [pow_add,mul_smul,hy,smul_zero]
  apply (X.chord_le_aff w (hi x).ne (f y)).trans_lt
  rw [World.loss_ultra,one_mul]
  apply World.sup_lt _ one_pos
  intro j
  rw [Pi.sub_apply]
  have h : (w).v (X.aff (f x) (i x) j - X.aff (f y) (i y) j) < 1 :=
    Disk.close hg (hres j)
  rwa [← hidx] at h

end QACorner.Good
#print axioms QACorner.Good.finite_disks
