import MRField.Release.ScoutAmbientSelect
import MRField.Release.ScoutAmbientSample

/-!
# Ramification support of the selected record

Apply the quietness of both spaces at a common canonical marking.
Normality of the kernel of the whole record then removes the choice
of marking. Splitting at the prime is unnecessary for this step.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace MRScout.Residual.Blocks
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField MRField.Ambient MRField.Isogeny MRField.Orbit MRField.Change
open Module Function Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {A : SAV.AbVar F}
    {p a l : ℕ} [hp : Fact p.Prime] (N : Candidates A p a l)
    (H : Block N)
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)


attribute [local instance] vector
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists MRField.Detection
variable {D : Type} [Group D] (φ : SAV.GK F →* D)
local notation "r" => MulEquiv.toMonoidHom (Arch.group F)
variable (base : TrivialOn N φ)
    (cyc : ∀ g ∈ φ.ker, ECPoints.Global.tateLine (Arch.number F) p ((Arch.group F) g) = 1)
variable (odd : 2 < p) (θ : Labels F p a) (s : Finset Marked)
    {W : Pool N H} (w : usable N H (testKernel φ) odd θ s W)

local notation "S" => MRField.Ambient.primal N H θ s base
local notation "Y" => target N H φ base cyc odd θ s w
variable {d : ℕ}
local notation "J" => MRField.Detection.indices S

local notation "Z" => Lists (I := J) S Y d
local notation "V" => Nat.card H.H

theorem quiet_record (q : Z) (v : Marked) (good : Good A p v.1)
    (new : ∀ t ∈ s, MRField.Ambient.site F v ≠ MRField.Ambient.site F t)
    (g : SAV.GK F) (hg : g ∈ quietAt F v) (hφ : g ∈ φ.ker) :
    Packet.down q g = 1 := by
  let u := MRField.Ambient.site F v
  let t : Marked := ⟨u.resPrime,pointAt u⟩
  have he : MRField.Ambient.site F t = u := finPlace_pointAt u
  have hr : u.resPrime = v.1 := Subtype.ext (resPrime_finPlace B v.2)
  have ht : Good A p t.1 := by
    change Good A p u.resPrime
    rw [hr]
    exact good
  have fresh (z : Marked) (hz : z ∈ s) : MRField.Ambient.site F t ≠ MRField.Ambient.site F z :=
    he.symm ▸ new z hz
  have outside : u ∉ Transport.exceptPlaces F (Good A p) := fun h => h ht
  have other : u ∉ site B '' (s : Set Point) := by
    rintro ⟨z,hz,eq⟩
    exact new z hz eq.symm
  obtain ⟨σ,hσ⟩ := MRField.Ambient.conjugator v t he.symm
  have hbase : σ*g*σ⁻¹ ∈ φ.ker := by
    simp [MonoidHom.mem_ker,MonoidHom.mem_ker.mp hφ]
  have hx := hσ g hg
  have hz : Packet.down q (σ*g*σ⁻¹) = 1 := by
    apply MRField.Detection.silent S Y (Packet.first q) q.dual hbase
    · intro i
      exact Subtype.ext ((Packet.first q i).prop.2.2.2 t ht fresh _ hx)
    intro i
    have hi : Arch.group F (σ*g*σ⁻¹) ∈ inertiaGroup u := by
      obtain ⟨a,ha,eq⟩ := hx
      rw [← eq]
      change Arch.group F (back a) ∈ inertiaGroup u
      rw [MulEquiv.apply_symm_apply]
      exact ha
    exact w.quiet _ (q.dual i).prop u outside other _ hi
  rw [map_mul,map_inv,map_mul,mul_inv_eq_one] at hz
  exact mul_left_cancel (hz.trans (mul_one _).symm)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.quiet_record
