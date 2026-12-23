import MRField.Release.QACornerScale
import MRField.Arch

/-! Relating the z coefficient of the integral action to a change of
vertices, for the original and inverse host twists. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace QACorner.Facets
open MRField MRField.Arch MRField.Orbit Finset
open OAI.NumberTheory.Transcendence Arith Arith.CFT
variable {K : Type} [Field K] [NumberField K] {p t m n : ℕ} [Fact p.Prime]
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι}
    (F : Facets (Coeff.pi p t) z J (SAV.GK K) U)
local notation "G" => SAV.GK K
local notation "s" => residue p t

/-- The rotation can be given in either orientation. -/
def Switch (n : ℕ) (r : Character K) : Prop :=
  ∃ u : G → Indices p t, (∀ g, coordinate (u g) (F.digit s g z)) ∧
    ((∀ g, asRoot (u g) ^ (p^t) = r g ^ (n/p)) ∨
      (∀ g, asRoot (u g) ^ (p^t) = (r g ^ (n/p))⁻¹))

variable {a b : Character K}
    (ha : orderOf (submark p (m+1) t a) = p^(t+1))
    (hb : orderOf (submark p (m+1) t b) = p^(t+1))
local notation "rot" => fun g : SAV.GK K => Character.rotation ha g / Character.rotation hb g

omit [NumberField K] in
theorem rotation_switch (bound : t ≤ m)
    (look : ∀ g : G, ∃ i : ℕ, generator (p^(t+1)) ^ i = (rot) g ∧
      F.a g z = ∑ j ∈ range i, Coeff.z p t ^ j) :
    F.Switch (p^(m+1)) (a / b) := by
  refine ⟨rot,?_,.inl (ratio_power ha hb bound)⟩
  intro g
  obtain ⟨i,eq,e⟩ := look g
  rw [digit,e]
  exact coordinate_sum _ _ eq

omit [NumberField K] in
theorem inverse_switch (bound : t ≤ m)
    (look : ∀ g : G, ∃ i : ℕ, generator (p^(t+1)) ^ i = ((rot) g)⁻¹ ∧
      F.a g z = ∑ j ∈ range i, Coeff.z p t ^ j) :
    F.Switch (p^(m+1)) (a / b) := by
  refine ⟨fun g => ((rot) g)⁻¹,?_,.inr ?_⟩
  · intro g
    obtain ⟨i,eq,e⟩ := look g
    rw [digit,e]
    exact coordinate_sum _ _ eq
  intro g
  rw [← ratio_power ha hb bound]
  simp only [asRoot,Subgroup.coe_inv,Units.val_inv_eq_inv_val,inv_pow]

theorem mark {r : Character K} (a : F.Switch n r)
    (η : GK (number K) →* Multiplicative (ZMod p))
    (eq : ∀ g, tateChar p (η g).toAdd = r ((group K).symm g) ^ (n/p)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ g, F.digit s g z = u * (η (group K g)).toAdd := by
  obtain ⟨u,e,sgn⟩ := a
  apply signed_scale (a := fun g => (η (group K g)).toAdd) e
  have id (g : G) : tateChar p (η (group K g)).toAdd = r g ^ (n/p) := by
    rw [eq,MulEquiv.symm_apply_apply]
  rcases sgn with h | h
  · exact .inl (fun g => (h g).trans (id g).symm)
  · exact .inr (fun g => (h g).trans (congrArg Inv.inv (id g)).symm)

end QACorner.Facets
#print axioms QACorner.Facets.rotation_switch
#print axioms QACorner.Facets.inverse_switch
#print axioms QACorner.Facets.mark
