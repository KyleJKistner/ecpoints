import MRField.Release.ScoutOneSided

/-!
# The old dual classes test the new prime

A primal class that satisfies the old conditions and is allowed to
ramify at just one additional site must pair to zero at that site.
The old classes can be kept unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable {N : Subgroup (GK B)} {E : Set (FinPlace B)} {J : Finset Point}
    {C : ∀ v : J, Submodule (ZMod p) (localGal B v.val.2 → H)}
    {W : Submodule (ZMod p) (GK B → Dual (ZMod p) H)} {odd : 2 < p}
    (w : Witnesses a N E C W odd) (v : Point)
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)

include w in
theorem permit : Relaxed a N E (insert v J) W := by
  refine ⟨w.finite,w.crossed,w.detected,w.classes,w.strict,?_⟩
  intro y hy u hu hn
  apply w.quiet y hy u hu
  rintro ⟨i,hi,e⟩
  exact hn ⟨i,Finset.mem_insert_of_mem hi,e⟩

include w in
theorem new_site (fresh : v ∉ J) (uniq : Set.InjOn (site B) (insert v J : Finset Point))
    {x : GK B → H} (hx : primal a id₀ x)
    (old : ∀ i : J, localize i.val x ∈ C i)
    (out : quiet_outside E (insert v J) x)
    {y : GK B → D} (hy : y ∈ W) :
    localPairing v odd y (localize v x) = 0 := by
  let f : Point → k := fun i => localPairing i odd y (localize i x)
  have total : ∑ i ∈ insert v J, f i = 0 := by
    rw [← Finset.sum_coe_sort]
    exact reciprocity a odd (permit a w v) uniq hx out hy
  have vanished : ∑ i ∈ J, f i = 0 :=
    Finset.sum_eq_zero (fun i hi => w.orthogonal y hy ⟨i,hi⟩ _ (old ⟨i,hi⟩))
  rw [Finset.sum_insert fresh,vanished,add_zero] at total
  exact total

omit [NumberField B] in
theorem local_cross {x : GK B → H} (hx : primal a id₀ x) :
    primal a π₁ (localize v x) := by
  refine ⟨hx.1.comp_continuous (continuous_resK B v.2),fun g t => ?_⟩
  rw [localize,map_mul,hx.2]
  rfl

end MRScout.Residual
#print axioms MRScout.Residual.permit
#print axioms MRScout.Residual.new_site
#print axioms MRScout.Residual.local_cross
