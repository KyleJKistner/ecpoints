import MRField.Release.Bridge.LocalCyclicKummer

/-!
# Multiplicativity and surjectivity of the local symbol

Use the archive's quotient of continuous scalar two-cocycles by
continuous coboundaries. The symbol is independent of the Kummer
representative and surjects whenever the local character is nonzero.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ECPoints.Global.LocalCyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "k" => ZMod p
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)

open Arith.CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L]
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (hKL : K ≤ L) (hker : GKrel K L = y.ker)
local notation "Y" => MonoidHom.comp y (resK K ι)
local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace L ι)
local notation "B" => base K p ι
local notation "aboveK" => FinPlace.over (comap_finPlace ι hKL)

open Selmer.ScalarRealization
local notation "M" => (Place.Completion v)ˣ
local notation "Q" => (Qpbar ℓ)ˣ

variable (d : localGal K ι →* Multiplicative (ZMod p)) (hd : LC₁ (𝓝) d)
  (H : Conditions ((tateLine K p).comp (resK K ι)) (𝓝))

include hd in
lemma cup_mem (z : Z (B).T) :
    (fun g j => z.val g * (d j).toAdd) ∈ cycles ψ (𝓝) := by
  rw [mem_cycles]
  constructor
  · intro g j
    refine ⟨_,z.property.1.eventually_eq g,_,hd j,fun a ha b hb => ?_⟩
    change z.val a = z.val g at ha
    change d b = d j at hb
    beta_reduce
    rw [ha,hb]
  · funext g j i
    have h : z.val (g*j) = ψ g * z.val j + z.val g := by rw [z.property.2,line_apply]
    have e : (d (j*i)).toAdd = (d j).toAdd + (d i).toAdd := congrArg toAdd (map_mul d j i)
    simp only [Boundary.d₂,h,e,Pi.zero_apply]
    ring

def cupCycle : Z (B).T →ₗ[k] cycles ψ (𝓝) where
  toFun z := ⟨_,cup_mem ι d hd z⟩
  map_add' z t := Subtype.ext (funext₂ fun g j => add_mul (z.val g) (t.val g) (d j).toAdd)
  map_smul' a z := Subtype.ext (funext₂ fun g j => mul_assoc a (z.val g) (d j).toAdd)

def cupClass : Z (B).T →ₗ[k] H.H2 := H.cls.comp (cupCycle ι d hd)

lemma cupClass_congr {a : M} {z t : Z (B).T}
    (hz : Represents ι a z) (ht : Represents ι a t) :
    cupClass ι d hd H z = cupClass ι d hd H t := by
  obtain ⟨u,hu⟩ := rep_change ι hz ht
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (H.cls_zero (cupCycle ι d hd (z-t))).mpr
  refine ⟨fun g => u * (d g).toAdd,fun g => (hd g).mono fun j hj => by beta_reduce; rw [hj],?_⟩
  funext g j
  have h : (d (g*j)).toAdd = (d g).toAdd + (d j).toAdd := congrArg toAdd (map_mul d g j)
  change ψ g * (u*(d j).toAdd) - u*(d (g*j)).toAdd + u*(d g).toAdd =
    (z.val g - t.val g) * (d j).toAdd
  rw [hu,h]
  ring

def symbol : M →* Multiplicative H.H2 :=
  MonoidHom.mk' (fun a => ofAdd (cupClass ι d hd H (chosen K p ι a))) (fun a b => by
    apply toAdd.injective
    change cupClass ι d hd H (chosen K p ι (a*b)) =
      cupClass ι d hd H (chosen K p ι a) + cupClass ι d hd H (chosen K p ι b)
    rw [← map_add]
    exact cupClass_congr ι d hd H (chosen_rep p ι _)
      (rep_mul ι (chosen_rep p ι _) (chosen_rep p ι _)))

theorem symbol_rep {a : M} {z : Z (B).T} (hz : Represents ι a z) :
    (symbol ι d hd H a).toAdd = cupClass ι d hd H z :=
  cupClass_congr ι d hd H (chosen_rep p ι a) hz

theorem symbol_apply (a : M) :
    (symbol ι d hd H a).toAdd = H.cls (cupCycle ι d hd (chosen K p ι a)) := rfl

theorem symbol_surjective (hn : d ≠ 1) : Surjective (symbol ι d hd H) := by
  intro u
  obtain ⟨z,hz⟩ := H.cls_surjective u.toAdd
  obtain ⟨lc,dd⟩ := mem_cycles.mp z.property
  obtain ⟨x,b,hb,e⟩ := decompose ι d hd hn lc dd
  obtain ⟨a,ha⟩ := represents_all ι x
  refine ⟨a,toAdd.injective ?_⟩
  rw [symbol_rep ι d hd H ha,← hz,eq_comm,← sub_eq_zero]
  change H.cls z - H.cls (cupCycle ι d hd x) = 0
  rw [← map_sub,H.cls_zero]
  exact ⟨b,hb,funext₂ e⟩

variable (p) in
def globalCycle (a : Kˣ) : Z (B).T := by
  let r := resK K ι
  refine ⟨Kummer.cocycle p a ∘ r,
    ((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a)).comp_continuous
      (continuous_resK K ι),fun g j => ?_⟩
  have h : tateLine K p (r g) * Kummer.cocycle p a (r j) -
      Kummer.cocycle p a (r g * r j) + Kummer.cocycle p a (r g) = 0 :=
    congrFun (congrFun (Kummer.closed p a) (r g)) (r j)
  rw [sub_add_eq_add_sub,sub_eq_zero] at h
  rw [line_apply,Function.comp_apply,map_mul]
  exact h.symm

variable (p) in
lemma global_rep (a : Kˣ) :
    Represents ι ((v).algebraUnits a) (globalCycle p ι a) := by
  let x := Units.mk0 (ι (root p a)) ((map_ne_zero _).mpr (root_ne a))
  refine ⟨x,Units.ext ?_,fun g => Units.ext ?_⟩
  · rw [Units.val_pow_eq_pow_val,embedUnit_val,Place.coe_algebraUnits,localMap_algebra]
    change ι (root p a)^p = _
    rw [← map_pow,root_pow]
  · rw [Units.val_div_eq_div_val]
    exact Kummer.char_local p a ι g

theorem symbol_global (a : Kˣ) :
    (symbol ι d hd H ((v).algebraUnits a)).toAdd =
      H.cls (cupCycle ι d hd (globalCycle p ι a)) :=
  symbol_rep ι d hd H (global_rep p ι a)

lemma cup_global (a : Kˣ) (g j : G) :
    (cupCycle ι d hd (globalCycle p ι a)).val g j =
      Kummer.cocycle p a (resK K ι g) * (d j).toAdd := rfl

end ECPoints.Global.LocalCyclic
#print axioms ECPoints.Global.LocalCyclic.symbol_surjective
#print axioms ECPoints.Global.LocalCyclic.symbol_global
