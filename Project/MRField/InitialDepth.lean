import MRChecks.Single

/-! # An arbitrary bounded loss of precision at the first vertex -/
noncomputable section
set_option autoImplicit false
namespace MRField.Initial
open MRChecks MRChecks.Power MRChecks.Scored MRChecks.Twin Submodule
variable {k colors l : ℕ} {L R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {π : R} (E : Side π l k colors L M) (v : L)

def covers := ∀ c, multiples π l M ≤ span R (E.read c ∅ v)

theorem one {t : Table k L} (h : v ∈ t ∅) (valid : covers E v) : depth E t := by
  intro c
  apply (valid c).trans
  apply le_sup_of_le_left
  exact span_mono fun x hx => ⟨∅,by simp,v,h,hx⟩

theorem orbit {G : Type} [Mul G] (ρ : G → Module.End R M)
    (α : G → R) (units : ∀ g, IsUnit (α g))
    {u : ℕ} (orbit : ∀ x ∉ multiples π u M,
      multiples π l M ≤ span R (Set.range fun g => ρ g x))
    (f : Fin colors → G → M)
    (crossed : ∀ c g h, f c (g*h) = f c g + α g • ρ g (f c h))
    (prim : ∀ c, ∃ g, f c g ∉ multiples π u M)
    (seen : ∀ c g, f c g ∈ E.read c ∅ v) : covers E v := by
  intro c
  obtain ⟨h,hp⟩ := prim c
  apply (orbit (f c h) hp).trans
  apply span_le.mpr
  rintro _ ⟨g,rfl⟩
  apply Stable.cancel _ (units g)
  have sub := (span R (E.read c ∅ v)).sub_mem (subset_span (seen c (g*h))) (subset_span (seen c g))
  rwa [crossed,add_sub_cancel_left] at sub

end MRField.Initial
#print axioms MRField.Initial.orbit
#print axioms MRField.Initial.one
