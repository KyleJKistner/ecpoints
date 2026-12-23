import MRField.Release.Bridge.LocalCyclicCup
import MRField.Release.Selmer.ScalarRealH2

/-!
# Kummer representatives at arbitrary embeddings

A choice of p-th root gives a cocycle in the coordinates of the chosen
embedding. Changing that root adds a principal cocycle. Every local
Tate-line cocycle is obtained, even before passing to cohomology.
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

def μ (a : k) : Q :=
  Units.mk0 (ι (tateChar p a)) ((map_ne_zero _).mpr (tateChar_ne_zero _))

lemma μ_add (a b : k) : μ ι (a+b) = μ ι a * μ ι b := by
  apply Units.ext
  change ι (tateChar p (a+b)) = ι (tateChar p a) * ι (tateChar p b)
  rw [AddChar.map_add_eq_mul,map_mul]

lemma μ_sub (a b : k) : μ ι (a-b) = μ ι a / μ ι b := by
  apply mul_right_cancel (b := μ ι b)
  rw [← μ_add,sub_add_cancel,div_mul_cancel]

variable (p) in
lemma μ_injective : Injective (μ (p := p) ι) :=
  fun _ _ e => injective_tateChar p (ι.injective (congrArg Units.val e))

lemma μ_surj {x : Q} (hx : x^p = 1) : ∃ a : k, μ ι a = x := by
  obtain ⟨s,hs,e⟩ := root_factor p ι
  obtain ⟨a,rfl⟩ := Base.exists_root ℓ p hx
  exact ⟨s⁻¹*a,Units.ext ((e _).symm.trans (by rw [mul_inv_cancel_left₀ hs]))⟩

lemma μ_act (g : G) (u : k) : (B).act g (μ ι u) = μ ι (ψ g * u) := by
  apply Units.ext
  change g.val (ι (tateChar p u)) = ι (tateChar p ((modCyc p (resQ ι g)).val * u))
  rw [← gal_tateChar,resQ_apply]

def Represents (a : M) (z : Z (B).T) : Prop :=
  ∃ x : Q, x^p = embedUnit K ι a ∧ ∀ g, μ ι (z.val g) = (B).act g x / x

variable (p) in
lemma exists_rep (a : M) : ∃ z : Z (B).T, Represents ι a z := by
  obtain ⟨x,hx⟩ := ECPoints.Local.FieldBase.surj_pow (p := p) (ℓ := ℓ) (embedUnit K ι a)
  have hp : x.val ^ p = localMap K ι a.val := by
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val hx
  obtain ⟨z,hz⟩ := unit_witness ι a x hp
  obtain ⟨s,hs,e⟩ := root_factor p ι
  refine ⟨s⁻¹ • z,x,hx,fun g => ?_⟩
  rw [← hz g]
  apply Units.ext
  change ι (tateChar p (s⁻¹ * z.val g)) = _
  rw [← e,mul_inv_cancel_left₀ hs]

lemma rep_mul {a b : M} {z t : Z (B).T}
    (hz : Represents ι a z) (ht : Represents ι b t) : Represents ι (a*b) (z+t) := by
  obtain ⟨x,hx,hz⟩ := hz
  obtain ⟨r,hr,ht⟩ := ht
  refine ⟨x*r,by rw [mul_pow,hx,hr,map_mul],fun g => ?_⟩
  change μ ι (z.val g + t.val g) = _
  rw [μ_add,hz,ht,map_mul,mul_div_mul_comm]

lemma rep_change {a : M} {z t : Z (B).T}
    (hz : Represents ι a z) (ht : Represents ι a t) :
    ∃ u : k, ∀ g, z.val g - t.val g = ψ g * u - u := by
  obtain ⟨x,hx,hz⟩ := hz
  obtain ⟨r,hr,ht⟩ := ht
  have h : (x/r)^p = 1 := by rw [div_pow,hx,hr,div_self']
  obtain ⟨u,hu⟩ := μ_surj ι h
  refine ⟨u,fun g => μ_injective p ι ?_⟩
  rw [μ_sub,μ_sub,← μ_act,hu,hz,ht,map_div,div_div_div_comm]

lemma cycle_closed (z : Z (B).T) : s1 ψ z.val = 0 := by
  funext g j
  have h := z.property.2 g j
  rw [line_apply] at h
  simp only [s1,h,Pi.zero_apply]
  abel

lemma represents_all (z : Z (B).T) : ∃ a, Represents ι a z := by
  obtain ⟨x,hx,e⟩ := Kummer.local_witness ι
    ((IsLocallyConstant.iff_eventually_eq _).mp z.property.1) (cycle_closed ι z)
  have hm : x^p ∈ (embedUnit K ι).range := by
    rw [embedUnit_range,Units.val_pow_eq_pow_val]
    exact (mem_localField K ι).mp hx
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,x,ha.symm,fun g => Units.ext ((e g).trans (Units.val_div_eq_div_val ((B).act g x) x).symm)⟩

variable (K p) in
def chosen (a : M) : Z (B).T := (exists_rep p ι a).choose

variable (K p) in
def κ (a : M) : G → k := (chosen K p ι a).val

variable (p) in
theorem chosen_rep (a : M) : Represents ι a (chosen K p ι a) := (exists_rep p ι a).choose_spec

variable (p) in
theorem κ_ratio (a : M) : ∃ x : Q, x.val^p = localMap K ι a.val ∧
    ∀ g, ι (tateChar p (κ K p ι a g)) = g.val x.val / x.val := by
  obtain ⟨x,hx,e⟩ := chosen_rep p ι a
  refine ⟨x,?_,fun g => (congrArg Units.val (e g)).trans (Units.val_div_eq_div_val _ _)⟩
  rw [← Units.val_pow_eq_pow_val,hx,embedUnit_val]

variable (p) in
theorem κ_lc (a : M) : LC₁ (𝓝) (κ K p ι a) :=
  (IsLocallyConstant.iff_eventually_eq _).mp (chosen K p ι a).property.1

variable (p) in
theorem κ_closed (a : M) : s1 ψ (κ K p ι a) = 0 := cycle_closed ι (chosen K p ι a)

end ECPoints.Global.LocalCyclic
#print axioms ECPoints.Global.LocalCyclic.κ_ratio
#print axioms ECPoints.Global.LocalCyclic.rep_change
#print axioms ECPoints.Global.LocalCyclic.represents_all
