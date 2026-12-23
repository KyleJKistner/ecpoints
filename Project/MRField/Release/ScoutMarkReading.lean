import MRField.Release.ScoutMarkTerm

/-!
# From the Hecke label to the signed term at either test place

Ramification gives a normalized tame element. The input for the actual
change of character only specifies its restriction to inertia. The
Frobenius used is arithmetic, the inverse of the supplied geometric lift.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5700
namespace MRScout.Mark
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {ψ : Hecke K} {n j : ℕ} [NeZero n]
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (odd : 2 < p) (m : Match (galCharacter y hy) ψ) (sur : Surjective y)
attribute [local instance] ECPoints.Global.Cyclic.reciprocity

include m in
theorem inertia_onto (ram : ¬ψ.Unramified V) (s : ZMod p) :
    ∃ g : G, g.val ∈ Arith.Local.inertia ℓ ∧ (y (π g)).toAdd = s := by
  rw [m.unramified_iff ι] at ram
  push Not at ram
  obtain ⟨g,hg,ne⟩ := ram
  let r := (y (π g)).toAdd
  have nr : r ≠ 0 := by
    intro eq
    apply ne
    rw [galCharacter_apply,show (y (π g)).toAdd = 0 from eq,AddChar.map_zero_eq_one]
  let k := (s/r).val
  have he : k • r = s := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nr]
  refine ⟨g^k,Subgroup.pow_mem _ hg k,?_⟩
  rw [map_pow,map_pow,toAdd_pow]
  exact he

structure Data (K : IntermediateField ℚ ℂ) [NumberField K] (p : ℕ) [Fact p.Prime]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) where
  size : ℕ
  quotient : ℕ
  nonzero : size ≠ 0
  prime_to : ¬ℓ ∣ p
  multiple : p ∣ size
  cardinal : size*quotient+1 = resCard K ι
  character : GK K →* Multiplicative (ZMod p)
  lc : LC₁ (𝓝) character
  hecke : Hecke K
  match_char : Match (galCharacter character lc) hecke
  away : ∀ v, v ≠ finPlace K ι → hecke.Unramified v
  active : ¬hecke.Unramified (finPlace K ι)
  residue : Label ι p size quotient hecke

def Reads (m : Data K p ι) (w : cycles χ (𝓝)) (r value : ZMod p) : Prop :=
  ∃ (a b : G → ZMod p) (t : G),
    (∀ g h, a (g*h) = a g + a h) ∧
    (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → a g = r*(m.character (π g)).toAdd) ∧
    LC₁ (𝓝) b ∧ s1 χ b = 0 ∧ (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → b g = 0) ∧
    IsGeoFrob t.val R ∧ b t⁻¹ = value ∧
    (∀ g h, w.val g h = a g * (tateLine K p (π g) * b h))

theorem reading (d : Data K p ι) (w : cycles χ (𝓝)) (r value : ZMod p)
    (h : Reads ι d w r value) :
    invariant ι C odd ((C).cls w) = r * (-value) := by
  obtain ⟨a,b,t,ca,hi,lb,cb,ib,ht,rfl,hw⟩ := h
  let : NeZero d.size := ⟨d.nonzero⟩
  have onto : Surjective d.character := by
    intro s
    obtain ⟨g,_,e⟩ := inertia_onto ι d.character d.lc d.match_char d.active s.toAdd
    exact ⟨π g, toAdd.injective e⟩
  let c := fun g => (d.character (π g)).toAdd
  have cc (g h : G) : c (g*h) = c g + c h := by
    dsimp only [c]
    rw [map_mul,map_mul,toAdd_mul]
  have lc : LC₁ (𝓝) c := fun g =>
    (local_lc ι d.character d.lc g).mono fun _ e => congrArg toAdd e
  let v := test ι c b lc lb cc cb
  have hv : ∀ g h, v.val g h = c g * (tateLine K p (π g) * b h) := fun _ _ => rfl
  have hq : p*(d.quotient*(d.size/p))+1 = R := by
    rw [mul_comm d.quotient,← mul_assoc,Nat.mul_div_cancel' d.multiple,d.cardinal]
  have e := inertial ι (fixed ι d.prime_to hq) a c b ca cc cb ib r hi w v hw hv
  have ev := symbol ι d.character d.lc odd d.match_char onto d.prime_to d.multiple d.cardinal
    d.away d.active d.residue b lb cb ib v hv ht
  rw [e,map_smul,ev,smul_eq_mul]

end MRScout.Mark
#print axioms MRScout.Mark.inertia_onto
#print axioms MRScout.Mark.reading

