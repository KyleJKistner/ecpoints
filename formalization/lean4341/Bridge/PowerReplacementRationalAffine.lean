import Bridge.PowerReplacementRationalImage

/-!
# One orbit for the affine fixed-point condition

Over a prescribed linear value, the translation subgroup moves any
point to any other. A translation fixing one point fixes every point.
These two properties suffice, without choosing affine coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
namespace Affine
open Subgroup MulAction
open scoped Pointwise
variable {G Y : Type*} [Group G] [Group Y]
    (p : Nat.Primes) (f : G →* Y) (X : Type*) [MulAction G X]

structure Transport : Prop where
  fibre : ∀ b : Y, ∀ x y : X, ∃ a : G, f a = b ∧ a • x = y
  point : ∀ a : G, f a = 1 → ∀ x : X, a • x = x → ∀ y : X, a • y = y

def common : Subgroup G := f.ker ⊓ ⨅ x : X, stabilizer G x

theorem common_iff (a : G) : a ∈ common f X ↔ f a = 1 ∧ ∀ x : X, a • x = x := by
  simp only [common,mem_inf,MonoidHom.mem_ker,mem_iInf,mem_stabilizer_iff]

def block (u : Sylow p.val Y × X) : Subgroup G :=
  (u.1 : Subgroup Y).comap f ⊓ stabilizer G u.2

theorem block_iff (u : Sylow p.val Y × X) (a : G) :
    a ∈ block p f X u ↔ f a ∈ u.1 ∧ a • u.2 = u.2 := Iff.rfl

theorem common_le (u : Sylow p.val Y × X) : common f X ≤ block p f X u := by
  intro a ha
  obtain ⟨e,h⟩ := (common_iff f X a).mp ha
  exact (block_iff p f X u a).mpr ⟨by rw [e]; exact one_mem _,h _⟩

theorem conjugate (s : Sylow p.val Y) (x : X) (a : G) :
    block p f X (f a • s,a • x) =
      (block p f X (s,x)).map (MulAut.conj a).toMonoidHom := by
  ext y
  obtain ⟨g,rfl⟩ := (MulAut.conj a).surjective y
  change (MulAut.conj a).toMonoidHom g ∈ block p f X _ ↔
    (MulAut.conj a).toMonoidHom g ∈ _
  rw [Subgroup.mem_map_iff_mem (MulAut.conj a).injective]
  simp only [block_iff,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv,
    mul_smul,inv_smul_smul,smul_left_cancel_iff]
  have h : MulAut.conj (f a) • (f g) ∈ MulAut.conj (f a) • (s : Subgroup Y) ↔
      f g ∈ (s : Subgroup Y) := smul_mem_pointwise_smul_iff
  exact and_congr h Iff.rfl

variable (h : Transport f X)
include h

theorem nontrivial {u : Sylow p.val Y × X} {a : G} (ha : a ∈ block p f X u)
    (hn : a ∉ common f X) : f a ≠ 1 := by
  intro he
  exact hn ((common_iff f X a).mpr ⟨he,h.point a he u.2 ha.2⟩)

variable [Finite Y] (hY : Nat.card Y ∣ p.val * (p.val^2 - 1))
include hY

theorem unique_le {u v : Sylow p.val Y × X} {a : G} (hn : a ∉ common f X)
    (hu : a ∈ block p f X u) (hv : a ∈ block p f X v) : block p f X u ≤ block p f X v := by
  have hne := nontrivial p f X h hu hn
  have hi := sylow_generated p hY u.1 hu.1 hne
  have hj := sylow_generated p hY v.1 hv.1 hne
  intro b hb
  have hb' : f b ∈ zpowers (f a) := hi.symm ▸ (show f b ∈ (u.1 : Subgroup Y) from hb.1)
  obtain ⟨n,he : f a ^ n = f b⟩ := mem_powers_iff_mem_zpowers.mpr hb'
  have hz : f ((a ^ n)⁻¹ * b) = 1 := by rw [map_mul,map_inv,map_pow,he,inv_mul_cancel]
  have hfix : (a ^ n)⁻¹ * b ∈ stabilizer G u.2 :=
    (stabilizer G u.2).mul_mem ((stabilizer G u.2).inv_mem
      ((stabilizer G u.2).pow_mem hu.2 n)) hb.2
  have hfix' : (a ^ n)⁻¹ * b ∈ stabilizer G v.2 := h.point _ hz u.2 hfix v.2
  have e := (stabilizer G v.2).mul_mem ((stabilizer G v.2).pow_mem hv.2 n) hfix'
  rw [mul_inv_cancel_left] at e
  exact ⟨hj ▸ hb',e⟩

end Affine
end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.common_iff
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.common_le
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.conjugate
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.nontrivial
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.unique_le
