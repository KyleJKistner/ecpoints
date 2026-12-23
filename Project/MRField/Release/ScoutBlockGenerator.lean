import MRField.Release.ScoutBlockLabel

/-!
# Inertia action on the second level of a changed lattice

On a preimage of a first-level element the inverse generator adds
that element. Every phase adds a multiple of it. The quotient may
have changed, since the computation is with its own parameter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
namespace MRScout.Residual.Transport
open MRField Isogeny Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    (N : Family ρ p a l)

local notation "γ" => (generator (p^(a+1)))⁻¹

theorem generator_adds (x : N.Space) :
    N.action.act (1,γ) x = N.parameter x + x := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  have e : (mixed ρ p a).act (1,γ) u = root p a M u := by
    apply Subtype.ext
    funext j
    change ρ.act 1 (u.val (γ⁻¹*j)) = u.val (generator (p^(a+1))*j)
    rw [map_one,inv_inv]
    rfl
  change N.q ((mixed ρ p a).act (1,γ) u) = N.q (root p a M u - u) + N.q u
  rw [e,map_sub,sub_add_cancel]

theorem phase_power {x t : N.Space} (hx : N.parameter x = t)
    (ht : N.parameter t = 0) (m : ℕ) :
    N.action.act (1,γ^m) x = m • t + x := by
  induction m with
  | zero =>
    rw [pow_zero,zero_smul,zero_add]
    change N.action.act 1 x = _
    rw [map_one]
    rfl
  | succ m ih =>
    have step : ((1,γ^(m+1)) : G × Indices p a) = (1,γ) * (1,γ^m) := by
      simp [pow_succ']
    rw [step,map_mul,end_mul,ih,map_add,map_nsmul,
      generator_adds,generator_adds,hx,ht,zero_add,add_smul,one_smul,add_assoc]

theorem phase_multiple {x t : N.Space} (hx : N.parameter x = t)
    (ht : N.parameter t = 0) (j : Indices p a) :
    ∃ m : ℕ, N.action.act (1,j) x = m • t + x := by
  obtain ⟨m,hm⟩ := coordinates _ j⁻¹
  have h : γ^m = j := by rw [inv_pow,hm,inv_inv]
  exact ⟨m,h ▸ phase_power N hx ht m⟩

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.generator_adds
#print axioms MRScout.Residual.Transport.phase_power
#print axioms MRScout.Residual.Transport.phase_multiple
