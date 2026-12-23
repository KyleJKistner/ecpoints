import MRField.Release.ScoutNewSite
import MRField.Release.ScoutSplitPair

/-!
# The strict local obstruction at a new split prime

No choice of tame generator or normalization of its value is needed.
Every old Frobenius reading annihilates the inertia image of every
new global class. Any candidate local value separating such a reading
therefore fails to occur globally.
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

variable (split : ∀ g ∈ decompAt B v.2, a g = 1)
    (cycl : ∀ g ∈ decompAt B v.2, tateLine B p g = 1)
    (fresh : v ∉ J) (good : site B v ∉ E)
    (uniq : Set.InjOn (site B) (insert v J : Finset Point))

include fresh uniq in
theorem new_place : site B v ∉ site B '' (J : Set Point) := by
  rintro ⟨u,hu,he⟩
  have eu : u = v := uniq (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self _ _) he
  exact fresh (eu ▸ (show u ∈ J from hu))

include w split cycl fresh good uniq in
theorem quiet_new {y : GK B → D} (hy : y ∈ W) :
    ∀ g ∈ inertiaAt B v.2, y g = 0 := by
  intro g hg
  obtain ⟨σ,hσ⟩ := conjFrob_pointAt B v.2
  have hz := w.quiet y hy _ good (new_place v fresh uniq) _ ((hσ.inertia _).mp hg)
  have h := congrArg y (show g * σ⁻¹ = σ⁻¹ * MulAut.conj σ g from by
    simp [MulAut.conj_apply,mul_assoc])
  have hde := inertiaAt_le_decompAt B v.2 hg
  have law' := w.crossed y hy
  rw [law'.2,law'.2,hz,dual,dual,MonoidHom.id_apply,cycl g hde,
    map_inv a,split g hde,inv_one,one_smul] at h
  have e : y g + y σ⁻¹ = y σ⁻¹ := by
    simp only [LinearMap.zero_comp,smul_zero,add_zero] at h
    exact h
  exact add_right_cancel (e.trans (zero_add _).symm)

include w split cycl fresh good uniq in
theorem saves (away : ¬v.1.val ∣ p)
    {F : G} (fr : IsGeoFrob F.val (resCard B v.2))
    {x : GK B → H} (hx : primal a id₀ x)
    (old : ∀ i : J, localize i.val x ∈ C i)
    (out : quiet_outside E (insert v J) x)
    {y : GK B → D} (hy : y ∈ W) (i : G) (hi : i.val ∈ inertia v.1.val) :
    y (π₁ F⁻¹) (x (π₁ i)) = 0 :=
  inertia_obstruction a v split cycl (w.crossed y hy) odd away
    (quiet_new a w v split cycl fresh good uniq hy) fr (local_cross a v hx)
    (new_site a w v fresh uniq hx old out hy) i hi

end MRScout.Residual
#print axioms MRScout.Residual.new_place
#print axioms MRScout.Residual.quiet_new
#print axioms MRScout.Residual.saves
