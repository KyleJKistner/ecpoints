import MRField.Release.Bridge.IdeleMatch

/-!
# One global cocycle corrects every unwanted inertia value

The hypothesis on local cocycles records exactly the discrepancy between
a local restriction and an unramified primitive. No local Kummer class
is attached to an arbitrary one-cochain.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
namespace ECPoints.Global.Kummer
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.Idele
open Selmer.Primitive Selmer.Bar Filter Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace K)} {s : Set Nat.Primes}

/-- Correct a finite collection of local inertia restrictions by a
global Kummer cocycle. The support S may be larger than the places
above the rational primes used to clear the class group. -/
theorem correct_pow {n : ℕ} (clears : clearsPow (places K s) n) (hn : ¬p ∣ n)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s)
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (a : GK K → ZMod p) (fin : {v | ∃ i ∈ inertiaGroup v, a i ≠ 0}.Finite)
    (realize : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ), finPlace K ι ∉ S →
      ∃ b : localGal K ι → ZMod p, LC₁ (𝓝) b ∧
        s1 ((tateLine K p).comp (resK K ι)) b = 0 ∧
        ∀ g : localGal K ι, g.val ∈ inertia ℓ → b g = a (resK K ι g)) :
    ∃ f : GK K → ZMod p, LC₁ (𝓝) f ∧ s1 (tateLine K p) f = 0 ∧
      ∀ v ∉ S, ∀ i ∈ inertiaGroup v, f i = a i := by
  classical
  have choose_at (v : FinPlace K) :
      ∃ u : (Place.fin v).Completionˣ, (u ≠ 1 → ∃ i ∈ inertiaGroup v, a i ≠ 0) ∧
        (v ∉ S → ∀ t : Kˣ, v.abv t = ‖u.val‖ ^ n →
          ∀ i ∈ inertiaGroup v, cocycle p t i = n • a i) := by
    by_cases hv : v ∈ S
    · exact ⟨1,fun h => (h rfl).elim,fun h => (h hv).elim⟩
    by_cases ha : ∃ i ∈ inertiaGroup v, a i ≠ 0
    · obtain ⟨b,hb,d,he⟩ := realize v.resPrime.val (pointAt v) (by rwa [finPlace_pointAt])
      have h := target (pointAt v) (away v hv) hb d he
      rw [finPlace_pointAt] at h
      obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ => ha,fun _ => hu n⟩
    · push Not at ha
      refine ⟨1,fun h => (h rfl).elim,fun _ t ht i hi => ?_⟩
      rw [Units.val_one,norm_one,one_pow] at ht
      rw [trivial_at v (away v hv) t ht i hi,ha i hi,smul_zero]
  choose u hu using choose_at
  obtain ⟨t,ht⟩ := match_units clears u (fin.subset fun v hv => (hu v).1 hv)
  have nz : (n : ZMod p) ≠ 0 := fun e => hn ((ZMod.natCast_eq_zero_iff _ _).mp e)
  refine ⟨fun g => (n : ZMod p)⁻¹ * cocycle p t g,
    fun g => (lc p t g).mono fun _ h => congrArg (_ * ·) h,?_,fun v hv i hi => ?_⟩
  · funext g h
    have hc := congrFun (congrFun (closed p t) g) h
    simp only [s1,Pi.zero_apply] at hc ⊢
    rw [mul_left_comm (tateLine K p g),← mul_sub,← mul_add,hc,mul_zero]
  · change (n : ZMod p)⁻¹ * cocycle p t i = _
    rw [(hu v).2 hv t (ht v (larger v hv)) i hi,nsmul_eq_mul,inv_mul_cancel_left₀ nz]

end ECPoints.Global.Kummer

#print axioms ECPoints.Global.Kummer.correct_pow
