import MRField.Release.ScoutMarkedSupply

/-!
# Dual cocycles for any continuous finite residual action

Choose a splitting field internally. Its defining subgroup can be
made smaller than any given open normal subgroup. In particular the
constructed family is detected on the subgroup used for the later
sampling tests. All bounds precede the choice of moving marks.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)
    {H : Type} [AddCommGroup H] [Module (ZMod p) H] [FiniteDimensional (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "D" => Dual k H
open Orbits

variable (N : Subgroup (GK B)) [N.Normal] (op : IsOpen (N : Set (GK B)))
    (lc : IsLocallyConstant a) {E : Set (FinPlace B)}

local notation "id₀" => MonoidHom.id (GK B)

structure Relaxed (E : Set (FinPlace B)) (J : Finset Point)
    (W : Submodule k (GK B → D)) : Prop where
  finite : FiniteDimensional k W
  crossed : ∀ z ∈ W, law id₀ a z
  detected : ∀ z ∈ W, (∀ g ∈ N, z g = 0) → z = 0
  classes : ∀ z ∈ W, ∀ m : D, (∀ g, z g = dual id₀ a g m - m) → z = 0
  strict : ∀ z ∈ W, ∀ v ∈ E, ∀ g ∈ decompGroup v, z g = 0
  quiet : ∀ z ∈ W, ∀ v ∉ E, v ∉ site B '' (J : Set Point) → ∀ g ∈ inertiaGroup v, z g = 0

omit [FiniteDimensional (ZMod p) H] [N.Normal] [NumberField K] in
theorem package {Γ : Type} [Group Γ] (q : GK B →* Γ) (normal : q.ker = GKrel B K)
    (ρ : Γ →* H ≃ₗ[k] H) (eq : ρ.comp q = a) (sub : GKrel B K ≤ N)
    (fix : ∀ g, tateLine K p g = 1)
    {J : Finset Point} {W : Submodule k (GK B → D)}
    (w : usable h q ρ E (site B '' (J : Set Point)) W) :
    Relaxed a N E J W := by
  have act (g : GK B) (m : D) : dual id₀ a g m = dual q ρ g m := by
    rw [← eq,dual,dual,MonoidHom.id_apply,MonoidHom.comp_apply,map_inv]
  refine ⟨w.1,fun z hz => ⟨(w.2.1 z hz).1,fun g t => ?_⟩,
    fun z hz test => w.2.2.1 z hz (fun u => test _ (sub (show inclusion_GK h u ∈ GKrel B K from u.property))),
    fun z hz m e => no_boundary h q normal ρ fix w z hz m (fun g => (e g).trans ?_),
    w.2.2.2.1,w.2.2.2.2⟩
  · rw [act]
    exact (w.2.1 z hz).2 _ _
  · rw [act]

include op lc in
theorem classes (he : E.Finite) :
    ∃ C : ℕ, ∀ J : Finset Point, Set.InjOn (site B) J →
      ∃ W : Submodule k (GK B → D), Relaxed a N E J W ∧
        ∑ v ∈ J, finrank k (localFixed a v) ≤ finrank k W + C := by
  let R := N ⊓ a.ker ⊓ (tateLine B p).ker
  have ot : IsLocallyConstant (tateLine B p) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine B p)
  have o : IsOpen (R : Set (GK B)) := (op.inter (lc.isOpen_fiber 1)).inter (ot.isOpen_fiber 1)
  obtain ⟨K,hK,h,e⟩ := exists_GKrel_eq R o
  have : (GKrel B K).Normal := e.symm ▸ (inferInstance : R.Normal)
  let _ := incAlg h
  have sub : GKrel B K ≤ N := e.le.trans (inf_le_left.trans inf_le_left)
  have bound : (restrictRel h).ker ≤ a.ker := by
    rw [ker_restrictRel,e]
    exact inf_le_left.trans inf_le_right
  have fix (u : GK K) : tateLine K p u = 1 := by
    have hu : inclusion_GK h u ∈ R := e ▸ (show inclusion_GK h u ∈ GKrel B K from u.property)
    exact hu.2
  obtain ⟨r,hr⟩ := (restrictRel_surjective h).hasRightInverse
  let ρ := (restrictRel h).liftOfRightInverse r hr ⟨a,bound⟩
  have eq : ρ.comp (restrictRel h) = a :=
    (restrictRel h).liftOfRightInverse_comp r hr ⟨a,bound⟩
  obtain ⟨C,hC⟩ := marked h fix he ρ
  refine ⟨C,fun J un => ?_⟩
  obtain ⟨W,w,d⟩ := hC J un
  rw [eq] at d
  exact ⟨W,package h a N _ (ker_restrictRel h) ρ eq sub fix w,d⟩

end MRScout.Residual
#print axioms MRScout.Residual.Relaxed
#print axioms MRScout.Residual.package
#print axioms MRScout.Residual.classes
