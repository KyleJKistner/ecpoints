import Bridge.ProcyclicTiltSlotExtract

/-!
# The unprojected seed admits exactly the remaining conductor factors
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)

local notation "a₃" => assignment p d π E S hp hG hb K x
local notation "F₃" => Slot.factor p d π E S X K
local notation "N₄" => kwConductor (IntermediateField.fixedField K.seed.ker)

include hp hG in
theorem coprime_minimum {f : North.GQ →* G} (lc : IsLocallyConstant f)
    {n : ℕ} (had : Admits f n) (q : Nat.Primes) (hne : q ≠ p) (hr : Tame.read f q = 1) :
    (kwConductor (IntermediateField.fixedField f.ker)).Coprime q.val := by
  let f₀ : Characters G n := ⟨f,lc,n,had,le_rfl⟩
  obtain ⟨⟨w,u⟩,hu⟩ := (allEquiv p hp hG n).surjective f₀
  have he : combine w u = f := congrArg (fun y : Characters G n => y.val) hu
  have val : Split.value u q = 1 :=
    (read_value (p := p) ⟨w,u⟩ hne).symm.trans (by change Tame.read (combine w u) q = 1; rwa [he])
  rw [← he,exact_conductor]
  apply Nat.Coprime.mul_left
  · exact ((Nat.coprime_primes p.property q.property).mpr
      (fun h => hne (Subtype.ext h.symm))).pow_left _
  · apply Nat.Coprime.symm
    exact q.property.coprime_iff_not_dvd.mpr
      (fun h => (Split.value_ne_one_iff u q).mpr ((support_iff_dvd u q).mpr h) val)

include x in
theorem seed_lc : IsLocallyConstant K.seed := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  exact (slots p d π E S hp hG hb u).continuous_base hG u.val

theorem seed_clear (i : Fin K.m) (g : GLoc ((P₃) i)) (hg : g ∈ inertia ((P₃) i)) :
    K.seed (North.loc ((P₃) i) g) = 1 := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  exact (slots p d π E S hp hG hb u).old_clear hG u.val i g hg

theorem seed_away (q : Nat.Primes) (hq : q ∉ Set.range (P₃))
    (g : GLoc q) (hg : g ∈ inertia q) :
    K.seed (North.loc q g) = x.val.val.val (North.loc q g) := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  exact (slots p d π E S hp hG hb u).elsewhere hG u.val hq g hg

theorem seed_admits : Admits K.seed (N₃) := by
  obtain ⟨pos,ker⟩ := marked_modulus p hp hG x.val.val
  refine ⟨pos,?_⟩
  intro g hg
  have one (i : Fin K.m) : (F₃) i ((a₃) i) g = 1 := by
    have dv : ((a₃) i).val.1.val ∣ (N₃) := Trial.selected_divisor p d π E S hp hG hb K x i
    rw [Slot.factor,Replacement.Orientation.factor,MonoidHom.comp_apply,
      CyclFix.prime _ dv hg,map_one]
  have h := DFunLike.congr_fun (total_eq p d π E S hp hG hb K x) g
  simp only [MonoidHom.mul_apply,MonoidHom.finsetProd_apply,one,prod_const_one,mul_one] at h
  exact h.trans (MonoidHom.mem_ker.mp (ker hg))

theorem disjoint_conductors :
    (N₄) * ∏ i, ((P₃) i).val ∣ (N₃) := by
  have lc := seed_lc p d π E S hp hG hb K x
  have ad := seed_admits p d π E S hp hG hb K x
  have cop : (N₄).Coprime (∏ i, ((P₃) i).val) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    have out := (position p d π E S hp hG hb K x i).1
    exact coprime_minimum p hp hG lc ad _ (fun e => out (mem_union_left _ (mem_singleton.mpr e)))
      (seed_clear p d π E S hp hG hb K x i _ (lift_mem _))
  apply cop.mul_dvd_of_dvd_of_dvd (conductor_dvd p hp hG K.seed lc ad)
  have inj : Function.Injective (fun i => ((P₃) i).val) :=
    Subtype.val_injective.comp (R₃).distinct
  suffices h : (∏ a ∈ univ.image (fun i => ((P₃) i).val), a) ∣ (N₃) by
    rwa [Finset.prod_image inj.injOn] at h
  apply Finset.prod_primes_dvd
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ((P₃) i).property.prime
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Trial.selected_divisor p d π E S hp hG hb K x i

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.coprime_minimum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.seed_lc
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.seed_clear
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.seed_away
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.seed_admits
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.disjoint_conductors
