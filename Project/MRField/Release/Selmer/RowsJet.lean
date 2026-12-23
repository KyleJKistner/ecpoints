import MRField.Release.Selmer.RowsHalf
import MRField.Release.Selmer.ScalarRealization

/-!
# Residual radical criterion for the infinitesimal twist

The base trace and its dual-number extension are constructed from the
same scalar invariant data. Reduction therefore commutes with the trace
on all cochains. Reduction of the twist itself forgets the direction.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows

open DualNumber TrivSqZeroExt Frobenius Boundary Filter RawFibre Subcomplex ContinuousFibre
open scoped Selmer.Pairing

variable {R k W V Γ Λ ι : Type*} [CommRing R] [Field k] [Algebra k R]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module k V]
  [Group Γ] [Group Λ] [StarRing R] [StarRing k]
  {f : Translation.Form R W} {c : Cochain f Γ ι}
  {π : Λ →* Γ} {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V}

/-- Reduction data on the original coefficient representation, before
adjoining the infinitesimal parameter. -/
structure JetReduction (c : Cochain f Γ ι) (π : Λ →* Γ)
    (f₀ : Translation.Form k V) (L₀ : Λ →* Module.End k V) where
  ρ : R →ₐ[k] k
  p : W →+ V
  surj : Function.Surjective p
  kernel : ∀ x, p x = 0 → x ∈ RingHom.ker ρ • (⊤ : Submodule R W)
  act : ∀ g x, p (c.L (π g) x) = L₀ g (p x)
  pair : ∀ x y, ρ (f.pair x y) = f₀.pair (p x) (p y)

namespace JetReduction
variable (D : JetReduction c π f₀ L₀)

def jet : Jet.V R W →+ V := D.p.comp Jet.fst
def aug : R[ε] →+* k := D.ρ.toRingHom.comp (fstHom k R R).toRingHom

theorem onto : Function.Surjective D.jet := by
  intro y
  obtain ⟨x,hx⟩ := D.surj y
  exact ⟨Jet.incl R x,hx⟩

theorem action (dir : Direction Γ R) (g : Λ) (x : Jet.V R W) :
    D.jet (((Jet.L c dir).comp π) g x) = L₀ g (D.jet x) := D.act g (Jet.fst x)

theorem form (x y : Jet.V R W) :
    D.aug ((Jet.form f).pair x y) = f₀.pair (D.jet x) (D.jet y) :=
  D.pair (Jet.fst x) (Jet.fst y)


variable {m : Ideal R[ε]} [hm : m.IsMaximal] {n : ℕ}

theorem maximal (hI : m ^ n = ⊥) : m = RingHom.ker D.aug := by
  apply hm.eq_of_le (RingHom.ker_ne_top _)
  intro r hr
  have h := Ideal.pow_mem_pow hr n
  rw [hI,Ideal.mem_bot] at h
  rw [RingHom.mem_ker]
  apply eq_zero_of_pow_eq_zero (n:=n)
  rw [← map_pow,h,map_zero]

theorem jet_kernel (hI : m ^ n = ⊥) (x : Jet.V R W) (hx : D.jet x = 0) :
    x ∈ m • (⊤ : Submodule R[ε] (Jet.V R W)) := by
  have he : (ε : R[ε]) ∈ m := by
    rw [D.maximal hI, RingHom.mem_ker]
    exact map_zero D.ρ
  have h : Jet.incl R (Jet.fst x) ∈ m • (⊤ : Submodule R[ε] (Jet.V R W)) := by
    refine Submodule.smul_induction_on (p := fun z =>
      Jet.incl R z ∈ m • (⊤ : Submodule R[ε] (Jet.V R W)))
      (D.kernel (Jet.fst x) hx) ?_ ?_
    · intro r hr y _
      have hm' : (inl r : R[ε]) ∈ m := by
        rw [D.maximal hI]
        exact hr
      have eq : Jet.incl R (r • y) = (inl r : R[ε]) • Jet.incl R y := by
        apply Jet.ext <;> simp
      rw [eq]
      exact Submodule.smul_mem_smul hm' (Submodule.mem_top)
    · intro u v hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  have hx' := Submodule.add_mem _ h
    (Submodule.smul_mem_smul he (Submodule.mem_top :
      Jet.incl R (Jet.snd x) ∈ (⊤ : Submodule R[ε] (Jet.V R W))))
  rw [Jet.decomp] at hx'
  exact hx'


variable {S : Type*} [Fintype S] {H : Sites Λ S} {χ₀ : Λ →* k}
  {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}

include D in
theorem sim (hχ : ∀ g, c.χ (π g) = algebraMap k R (χ₀ g)) (g : Λ) (x y : V) :
    f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y := by
  obtain ⟨a,rfl⟩ := D.surj x
  obtain ⟨b,rfl⟩ := D.surj y
  rw [← D.act, ← D.act, ← D.pair, ← D.pair, c.sim, hχ, map_mul, D.ρ.commutes]
  rfl

theorem trace [FiniteDimensional k R] (T : ScalarRealization.Data H χ₀ N O)
    (z : H.Top R[ε]) : T.base (top H D.aug z) = D.aug (T.dual R z) :=
  (T.read R D.ρ.toLinearMap (TraceExtension.change H fst z)).symm

end JetReduction


variable {S J : Type*} [Fintype S] [Fintype J] [Finite k] [TrivialStar k]
  [FiniteDimensional k R] [Finite R[ε]] {m : Ideal R[ε]} [m.IsMaximal] {n : ℕ}
  {H : Sites Λ S} {χ₀ : Λ →* k}
  {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}

set_option maxHeartbeats 800000 in
/-- The radical implication for the actual infinitesimal deformation.
The only duality hypotheses are the ordinary compact support / global
and ordinary local Tate pairings on the original residual module. -/
theorem jet_radical (c : Cochain f Γ ι) (dir : Direction Γ R) (π : Λ →* Γ)
    (T : ScalarRealization.Data H χ₀ N O)
    (F : Diagram H ((Jet.L c dir).comp π) N O) (G : Diagram H L₀ N O)
    (hI : m ^ n = ⊥) (hχ : ∀ g, c.χ (π g) = algebraMap k R (χ₀ g))
    (red : JetReduction c π f₀ L₀)
    (positives : ∀ v, PositiveTerms red.jet m (F.pos v) (G.pos v))
    (good : ∀ v, (G.pos v).Good f₀ (χ₀.comp (H.loc v)))
    (vanish : ∀ v, Erase (G.pos v)) (frame : Half H L₀ O (plus G) J)
    (tateDual : LocalDuality H L₀ O f₀ T.base)
    (pt : CompactDuality H L₀ N O f₀ T.base)
    (z : F.Y) (dz : upper H ((Jet.L c dir).comp π) z.val = 0)
    (test : ∀ x : F.X, F.differential₁ x ∈ m • (⊤ : Submodule R[ε] F.Y) →
      T.dual R (left H (Jet.form f) ((Jet.L c dir).comp π) z.val x.val) ∈ m) :
    ∃ x, z - F.differential₁ x ∈ m • (⊤ : Submodule R[ε] F.Y) := by
  have hρ : ∀ r ∈ m, red.aug r = 0 := by
    rw [red.maximal hI]
    exact fun _ hr => hr
  exact diagram_radical F G red.onto (red.jet_kernel hI) positives (red.action dir)
    red.form hρ (red.trace T) good T.base_descends (red.sim hχ) vanish tateDual
    (diagram_maximal T.base_descends (red.sim hχ) tateDual G good vanish frame)
    pt z dz test

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.jet_radical
