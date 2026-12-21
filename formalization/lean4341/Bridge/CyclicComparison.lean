import Bridge.CyclicOutside
import Bridge.CyclicOrbit
import Bridge.ProcyclicRamCorrection

/-!
# Comparing local primitives in a splitting field

Transport the base primitive to a chosen place of the overfield. The
difference with the overfield primitive is a scalar one-cocycle with
only finitely many nonzero restrictions to inertia. Correct it by the
ramification character and retain both mixed differential identities.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

namespace Outside
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : ℕ} [Fact p.Prime] {S : Set (FinPlace K)} (hKL : K ≤ L)
local notation "R" => Subgroup.inclusion (GK_antitone hKL)
local notation "T" => upstairs S hKL
variable {z : cycles (tateLine K p) (𝓝)} (t : Outside S z) (w : FinPlace L)
local notation "v" => w.comap (inc hKL)
local notation "D" => localGal L (pointAt w)
local notation "u" => transportLocal hKL w
local notation "a" => resK K (pointAt (v))
local notation "j" => resK L (pointAt w)
local notation "s" => transporter hKL w

def raised (hw : w ∉ (T)) (x : D) : ZMod p :=
  translate z.val (s) ((a) ((u) x)) (t.val (v) hw ((u) x))

theorem raised_lc (hw : w ∉ (T)) : LC₁ (𝓝) (t.raised hKL w hw) := by
  have h := translate_lc (a) (continuous_resK K _) (mem_cycles.mp z.property).1 (s)
    (t.lc (v) hw)
  exact fun x => (continuous_transportLocal hKL w).continuousAt (h ((u) x))

theorem raised_db (hw : w ∉ (T)) :
    s1 ((tateLine L p).comp (j)) (t.raised hKL w hw) =
      fun x y => z.val ((R) ((j) x)) ((R) ((j) y)) :=
  translate_pull (a) ((R).comp (j)) (u) (mem_cycles.mp z.property).2 (s)
    (transportLocal_apply hKL w) (t.db (v) hw)

theorem raised_regular :
    ∀ᶠ w : FinPlace L in cofinite, ∀ hw : w ∉ (T), ∀ i : localGal L (pointAt w),
      i.val ∈ inertia w.resPrime.val → t.raised hKL w hw i = z.val 1 1 := by
  have ht := (FinPlace.tendsto_comap (inc hKL)).eventually
    ((regular_cofinite z).and (translate_cofinite z))
  refine ht.mono fun x hx hx' i hi => ?_
  have hd := transportLocal_inertia hKL x i hi
  rw [raised,t.regular (x.comap (inc hKL)) hx' hx.1 (transportLocal hKL x i) hd]
  exact hx.2 _ ⟨transportLocal hKL x i,hd,rfl⟩ _

variable (b : GK L → ZMod p) (hb : LC₁ (𝓝) b)
  (db : s1 (tateLine L p) b = fun x y => z.val (Subgroup.inclusion (GK_antitone hKL) x)
    (Subgroup.inclusion (GK_antitone hKL) y))

def discrepancy (hw : w ∉ (T)) : (D) → ZMod p :=
  b ∘ (j) - t.raised hKL w hw

include hb db in
theorem discrepancy_cocycle (hw : w ∉ (T)) :
    LC₁ (𝓝) (t.discrepancy hKL w b hw) ∧
      s1 ((tateLine L p).comp (j)) (t.discrepancy hKL w b hw) = 0 := by
  refine ⟨difference_lc (fun x => (continuous_resK L (pointAt w)).continuousAt (hb _))
    (t.raised_lc hKL w hw),?_⟩
  rw [discrepancy,difference_s1,restrict_s1,db,t.raised_db]
  exact sub_self _

include hb db in
theorem discrepancy_finite :
    {x | ∃ (hx : x ∉ (T)) (i : localGal L (pointAt x)),
        i.val ∈ inertia x.resPrime.val ∧ t.discrepancy hKL x b hx i ≠ 0}.Finite := by
  have hr := (residuePrime_cofinite L).eventually (eventually_inertial_value hb)
  have hone : b 1 = z.val 1 1 := identity_value (ψ := tateLine K p) (r := (R))
    (z := z.val) db
  refine (eventually_cofinite.mp ((t.raised_regular hKL).and hr)).subset ?_
  rintro x ⟨hx,i,hi,ne⟩ e
  apply ne
  rw [discrepancy,Pi.sub_apply,Function.comp_apply,e.2 (pointAt x) i hi,hone,
    e.1 hx i hi,sub_self]

end Outside
end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.Outside.discrepancy_cocycle
#print axioms ECPoints.Global.Cyclic.Outside.discrepancy_finite
