import Bridge.ProcyclicAbsoluteSel

/-!
# Redundancy of the real place for the geometric primary twist at odd p

Every cocycle is already principal over the real decomposition group
with values in the primary torsion. Mapping to complex points therefore
meets the geometric local condition for any choice of lift to GQ.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL
open KummerPreimage.Tower

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "A₀" => absoluteTuples E p
local notation "T₀" => absolutePrimary E p
local notation "O₀" => Cyclo.Data.integralOrder C p.property (Nat.card_zmod _)

open Bar FibreSubgroup AllPlaces
open OAI.NumberTheory.RankCircuits.XL Gal Reef
variable (α : Additive North.GQ →+ Fin p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

abbrev realPlace : Gal(ℂ/ℝ) →* North.GQ :=
  North.resC.comp (AlgEquiv.restrictScalarsHom ℚ)

private lemma real_cases (g : Gal(ℂ/ℝ)) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun x => DFunLike.congr_fun h x)
  · exact Or.inr (AlgEquiv.ext fun x => DFunLike.congr_fun h x)

theorem absolute_real (odd : 3 ≤ p.val) (j : Gal(ℂ/ℝ) →* North.GQ) :
    letI := M₀
    ∀ z : cycles (H₀) (𝓝), ∃ b : T₀, ∀ g, (H₀) (j g) b - b = z.val (j g) := by
  let := M₀
  intro z
  have two : IsUnit (2 : J) := C.unit _ (by
    rw [map_ofNat]
    exact Frames.two_ne odd)
  obtain ⟨r,hr⟩ := two.exists_right_inv
  let c := j Complex.conjAe
  have hc : c*c = 1 := by
    rw [show c = j Complex.conjAe from rfl,← map_mul,
        show Complex.conjAe * Complex.conjAe = 1 from
          AlgEquiv.ext fun x => star_star x,map_one]
  have hz : d1 (H₀) z.val = 0 := z.property.2
  have one : z.val 1 = 0 := by
    have h : (H₀) 1 (z.val 1) - z.val (1*1) + z.val 1 = 0 := congrFun (congrFun hz 1) 1
    rwa [one_mul,map_one,Module.End.one_apply,sub_self,zero_add] at h
  have anti : (H₀) c (z.val c) = -z.val c := by
    have h : (H₀) c (z.val c) - z.val (c*c) + z.val c = 0 := congrFun (congrFun hz c) c
    rw [hc,one,sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨r • -z.val c,fun g => ?_⟩
  rcases real_cases g with rfl | rfl
  · rw [map_one,map_one,Module.End.one_apply,sub_self,one]
  · change (H₀) c (r • -z.val c) - r • -z.val c = z.val c
    rw [map_smul,map_neg,anti,neg_neg,smul_neg,sub_neg_eq_add,
      ← add_smul,← two_mul,hr,one_smul]

/-- The action on the points of the curve over the archimedean closure. -/
noncomputable def complexAction :
    Gal(ℂ/ℝ) →* AddMonoid.End (Pt (spread E ℂ)) where
  toFun g := Pt.act (g : ℂ →+* ℂ)
  map_one' := AddMonoidHom.ext fun x => Pt.act_id x
  map_mul' g h := AddMonoidHom.ext fun x =>
    (Pt.act_act (h : ℂ →+* ℂ) x (g : ℂ →+* ℂ)).symm

noncomputable abbrev realTwist (j : Gal(ℂ/ℝ) →* North.GQ) :=
  Twist.action (complexAction E)
    (α.comp (MonoidHom.toAdditive j))

noncomputable abbrev complexMap (ι : North.QB →+* ℂ) :=
  Twist.map (p := p.val) (Pt.act (A := E) ι)

theorem complex_equivariant (j : Gal(ℂ/ℝ) →* North.GQ) (ι : North.QB →+* ℂ)
    (h : ∀ g x, ι (j g x) = g (ι x)) (g : Gal(ℂ/ℝ)) (x : T₀) :
    letI := M₀
    complexMap E p ι ((H₀) (j g) x).val =
      realTwist E p α j g (complexMap E p ι x.val) := by
  let := M₀
  apply Subtype.ext
  funext i
  rw [absolute_rep_val]
  let P := x.val.val (i - α (.ofMul (j g)))
  change Pt.act ι (Pt.act (j g : North.QB →+* North.QB) P) =
    Pt.act (g : ℂ →+* ℂ) (Pt.act ι P)
  rw [Pt.act_act,Pt.act_act]
  exact congrArg (fun r => Pt.act r P) (RingHom.ext (h g))

theorem absolute_real_at (odd : 3 ≤ p.val) (j : Gal(ℂ/ℝ) →* North.GQ)
    (ι : North.QB →+* ℂ) (h : ∀ g x, ι (j g x) = g (ι x)) :
    letI := M₀
    ∀ z : cycles (H₀) (𝓝), Principal (realTwist E p α j)
      (fun g => complexMap E p ι (z.val (j g)).val) := by
  let := M₀
  intro z
  obtain ⟨b,hb⟩ := absolute_real E p C α odd j z
  refine ⟨complexMap E p ι b.val,funext fun g => ?_⟩
  change realTwist E p α j g (complexMap E p ι b.val) - complexMap E p ι b.val =
    complexMap E p ι (z.val (j g)).val
  rw [← complex_equivariant E p C α j ι h,← map_sub,← hb g]
  rfl

theorem absolute_real_geometric (odd : 3 ≤ p.val) :
    letI := M₀
    ∀ z : cycles (H₀) (𝓝), Principal (realTwist E p α realPlace)
      (fun g => complexMap E p North.arch (z.val (realPlace g)).val) :=
  absolute_real_at E p C α odd realPlace North.arch
    (fun g x => North.arch_resC (g.restrictScalars ℚ) x)

variable [E.IsElliptic]

theorem absolute_mem_all (odd : 3 ≤ p.val) :
    letI := M₀
    ∀ z : cycles (H₀) (𝓝), (boundaries (H₀) (𝓝)).mkQ z ∈ absoluteSelWith E p C α ↔
      (∀ v : Nat.Primes, Principal (Twist.localU E p v (absoluteChar p α v))
        (fun g => absoluteLocal E p v (z.val (North.loc v g)).val)) ∧
      Principal (realTwist E p α realPlace)
        (fun g => complexMap E p North.arch (z.val (realPlace g)).val) := by
  let := M₀
  intro z
  rw [absolute_mem E p C α z]
  exact ⟨fun h => ⟨h,absolute_real_geometric E p C α odd z⟩,And.left⟩

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.absolute_real
#print axioms ECPoints.Global.NorthBridge.Signed.complex_equivariant
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_real_at
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_real_geometric
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_mem_all
