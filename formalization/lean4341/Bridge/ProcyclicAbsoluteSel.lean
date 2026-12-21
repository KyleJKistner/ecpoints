import Bridge.ProcyclicAbsoluteModule

/-!
# Infinite Kummer classes of the geometric signed twist

The definition uses only a rational curve, a prime and an absolute
character, with an optional choice of cyclotomic coefficient data.
The local condition at every finite prime is principality in all
geometric zero-sum tuples.
The root acts by rotation, so the condition is a cyclotomic submodule.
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

noncomputable abbrev absoluteChar (p : Nat.Primes) (α : Additive North.GQ →+ Fin p.val)
    (q : Nat.Primes) : Additive (North.GLoc q) →+ Fin p.val :=
  Twist.restrictChar p q α

section Bound
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

theorem absolute_h1_primary :
    letI := M₀
    ∀ (L : G →* Module.End J (T₀)) (y : H1 L (𝓝)), ∃ n : ℕ, C.π ^ n • y = 0 := by
  let := M₀
  intro L y
  obtain ⟨z,rfl⟩ := (boundaries L (𝓝)).mkQ_surjective y
  obtain ⟨n,hn⟩ := Wild.bounded (Twist.compact G) (absolute_torsion E p C) z.property.1
  exact ⟨n,by rw [← map_smul,show C.π ^ n • z = 0 from Subtype.ext (funext hn),map_zero]⟩

end Bound

variable [E.IsElliptic] (q : Nat.Primes)
local notation "G₀" => North.GLoc q
local notation "j₀" => North.loc q
local notation "U₀" => Twist.localU E p q (absoluteChar p α q)
local notation "L₀" => MonoidHom.comp (H₀) (j₀)
local notation "i₀" => absoluteLocal E p q

theorem absolute_loc_act (g : G₀) (x : T₀) :
    letI := M₀
    (i₀) (((L₀) g) x).val = (U₀) g ((i₀) x.val) := by
  let := M₀
  have eq : absoluteTwist E p α = Twist.globalU E p (Tate.model p).C
      (Tate.model p).complete α := by
    apply MonoidHom.ext
    intro t
    apply AddMonoidHom.ext
    intro y
    exact Subtype.ext (funext fun i =>
      (Twist.globalU_apply E p (Tate.model p).C (Tate.model p).complete α t y i).symm)
  rw [MonoidHom.comp_apply,absolute_rep_val,eq]
  exact Twist.equiv E p q (Tate.model p).C (Tate.model p).complete α g x.val


noncomputable def absoluteEmbedding :
    letI := M₀
    Embedding (L₀) (U₀) :=
  letI := M₀
  { i := (i₀).comp (T₀).subtype
    injective := (Twist.map_injective (Pt.act_injective (A := E) (North.via q))).comp
      Subtype.val_injective
    act := absolute_loc_act E p C α q }

local notation "K₀" => absoluteEmbedding E p C α q

theorem absolute_local_root :
    letI := M₀
    ∀ y ∈ Wild.kummer (K₀) (𝓝), C.u • y ∈ Wild.kummer (K₀) (𝓝) := by
  let := M₀
  intro y
  obtain ⟨z,rfl⟩ := (boundaries (L₀) (𝓝)).mkQ_surjective y
  rw [← map_smul,Wild.mem_kummer,Wild.mem_kummer]
  rintro ⟨b,hb⟩
  refine ⟨rotate p.val _ b,funext fun g => ?_⟩
  have h : (U₀) g b - b = (i₀) (z.val g).val := congrFun hb g
  change (U₀) g (rotate p.val _ b) - rotate p.val _ b =
    (i₀) (C.u • z.val g).val
  rw [absolute_rotate E p C,Twist.localU,Twist.commute,← map_sub]
  exact congrArg (rotate p.val _) h


noncomputable def absoluteLocalKummer :
    letI := M₀
    Submodule J (H1 (L₀) (𝓝)) :=
  letI := M₀
  { carrier := (Wild.kummer (K₀) (𝓝) : Set (H1 (L₀) (𝓝)))
    zero_mem' := (Wild.kummer (K₀) (𝓝)).zero_mem
    add_mem' := (Wild.kummer (K₀) (𝓝)).add_mem
    smul_mem' := fun r x hx => PrimaryOrder.stable_of_root C
      (C.digits (C.prime p.property (Nat.card_zmod _)))
      (absolute_h1_primary E p C (L₀)) (Wild.kummer (K₀) (𝓝))
      (absolute_local_root E p C α q) r x hx }

theorem absoluteLocalKummer_mk :
    letI := M₀
    ∀ z : cycles (L₀) (𝓝), (boundaries _ _).mkQ z ∈ absoluteLocalKummer E p C α q ↔
      Principal (U₀) (fun g => (i₀) (z.val g).val) :=
  letI := M₀
  fun z => Wild.mem_kummer (E := K₀) z

noncomputable abbrev absoluteRestriction :
    letI := M₀
    H1 (H₀) (𝓝) →ₗ[J] H1 (L₀) (𝓝) :=
  letI := M₀
  pullH (H₀) (L₀) (j₀) (fun _ => (North.continuous_loc q).continuousAt) (fun _ => rfl)

/-- The full primary-tuple Selmer group, using actual local geometric points
at every finite prime. -/
noncomputable def absoluteSelWith :
    letI := M₀
    Submodule J (H1 (H₀) (𝓝)) :=
  letI := M₀
  ⨅ v : Nat.Primes, (absoluteLocalKummer E p C α v).comap (absoluteRestriction E p C α v)

noncomputable abbrev absoluteSel :=
  absoluteSelWith E p (Tate.model p).C α

theorem absolute_mem :
    letI := M₀
    ∀ z : cycles (H₀) (𝓝), (boundaries _ _).mkQ z ∈ absoluteSelWith E p C α ↔
      ∀ v : Nat.Primes, Principal (Twist.localU E p v (absoluteChar p α v))
        (fun g => absoluteLocal E p v (z.val (North.loc v g)).val) := by
  let := M₀
  intro z
  rw [absoluteSelWith,Submodule.mem_iInf]
  apply forall_congr'
  intro v
  exact absoluteLocalKummer_mk E p C α v
    (pullZ (H₀) ((H₀).comp (North.loc v)) (North.loc v)
      (fun _ => (North.continuous_loc v).continuousAt) (fun _ => rfl) z)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.absoluteRep
#print axioms ECPoints.Global.NorthBridge.Signed.absoluteLocalKummer
#print axioms ECPoints.Global.NorthBridge.Signed.absoluteSel
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_mem
