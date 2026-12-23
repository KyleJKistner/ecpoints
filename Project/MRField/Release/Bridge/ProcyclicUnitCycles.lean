import MRField.Release.Bridge.ProcyclicClassRank

/-!
# Kummer generation over a clearing support

For a trivial Tate action, every continuous additive character on GKS T
is induced by a T-unit. Here T is the set of finite places over a
clearing set of rational primes containing p. No detection hypothesis
is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Arith.Idele
open Selmer.Primitive Selmer.Bar Module
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace K)} {t : Set Nat.Primes}
  (fix : ∀ g, tateLine K p g = 1)

local notation "k" => ZMod p

/-- The actual OAI additive character space. -/
abbrev Characters (p : ℕ) [Fact p.Prime] (S : Set (FinPlace K)) :=
  Z (trivR (ZMod p) (GKS S))

theorem value_one (f : Characters p S) : f.val 1 = 0 := by
  have h : f.val (1*1) = f.val 1 + f.val 1 := f.property.2 1 1
  rw [one_mul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

local notation "π" => QuotientGroup.mk' (ramKernel S)

include fix in
theorem character_kummer (f : Characters p S) :
    ∃ a : Kˣ, ∀ g : GK K, f.val (π g) = Kummer.cocycle p a g := by
  have lc : LC₁ (𝓝) (f.val ∘ π) :=
    (IsLocallyConstant.iff_eventually_eq _).mp
      (f.property.1.comp_continuous QuotientGroup.continuous_mk)
  apply kummer_all fix lc
  funext g h
  rw [s1,fix,one_mul,Function.comp_apply,Function.comp_apply,Function.comp_apply,map_mul,
    show f.val (π g * π h) = f.val (π h) + f.val (π g) from f.property.2 _ _,
    Pi.zero_apply,Pi.zero_apply]
  abel

theorem valuation_of_character (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    {f : Characters p S} {a : Kˣ}
    (h : ∀ g : GK K, f.val (π g) = Kummer.cocycle p a g) :
    ∀ v ∉ S, (valuation v a : k) = 0 := by
  intro v hv
  obtain ⟨i,hi,ne⟩ := tame_nonzero p v
  have e := h i
  rw [cocycle_tame (away v hv) a hi,
    show π i = 1 from (QuotientGroup.eq_one_iff _).mpr
      (inertiaGroup_le_ramKernel S hv hi),value_one] at e
  exact (mul_eq_zero.mp e.symm).resolve_right ne

include fix in
theorem mod_power {a b x : Kˣ} (e : b = a / x^p) (g : GK K) :
    Kummer.cocycle p b g = Kummer.cocycle p a g := by
  obtain ⟨ζ,hζ⟩ := Detection.primitive fix
  have eq : CFT.Kummer.symbol hζ b = CFT.Kummer.symbol hζ a := by
    rw [e,map_div,map_pow,CFT.Kummer.symbol_pow,div_one]
  apply injective_tateChar p
  rw [Kummer.char_eq,Kummer.char_eq]
  exact congrArg (fun y : CFT.GalChar K => y g) eq

variable (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ t) (hc : Clears K t)
local notation "T" => Detection.support K t
include fix hp hc

theorem character_unit (z : Characters p T) :
    ∃ u : SUnits K t, Detection.cycle fix hp u = z := by
  obtain ⟨a,ha⟩ := character_kummer fix z
  obtain ⟨u,x,e⟩ := clear_power hc a (valuation_of_character (Detection.away hp) ha)
  refine ⟨u,Subtype.ext (funext fun g => ?_)⟩
  obtain ⟨i,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel T) g
  rw [Detection.cycle_apply,mod_power fix e,ha]

theorem space_top : Detection.space fix hp = ⊤ :=
  eq_top_iff.mpr fun z _ => (Detection.space_mem fix hp z).mpr (character_unit fix hp hc z)

theorem large_finite (ht : t.Finite) : Finite (Characters p T) := by
  have := Detection.space_finite fix hp ht
  exact Finite.of_surjective (fun x : Detection.space fix hp => x.val)
    (fun z => ⟨⟨z,(Detection.space_mem fix hp z).mpr (character_unit fix hp hc z)⟩,rfl⟩)

theorem large_rank (odd : 2 < p) (ht : t.Finite) :
    finrank k (Characters p T) = Nat.card (T) + finrank ℚ K / 2 := by
  have e := Detection.space_rank fix hp odd ht
  rw [space_top fix hp hc,finrank_top] at e
  exact e

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.character_unit
#print axioms ECPoints.Global.Procyclic.Defect.large_rank
