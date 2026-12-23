import MRField.Release.Bridge.KummerMatch

/-!
# Matching finitely many local values up to units

A simple use of the idèle factorization from openai/math. Every finite
place outside the support gets the n-th power of its requested absolute value. The
request must be one at all but finitely many places. No condition on
the infinite places is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.Idele Filter

section Match
variable {F : Type} [Field F] [NumberField F] {s : Set Nat.Primes}

theorem match_units {n : ℕ} (h : clearsPow (places F s) n) (u : ∀ v : FinPlace F, (Place.fin v).Completionˣ)
    (fin : {v | u v ≠ 1}.Finite) :
    ∃ a : Fˣ, ∀ v : FinPlace F, v.resPrime ∉ s → v.abv a = ‖(u v).val‖ ^ n := by
  let x : ∀ v : Place F, v.Completionˣ
    | .inf _ => 1
    | .fin v => u v
  have hx : ∀ᶠ v in cofinite, x v ∈ v.subgroup := by
    rw [eventually_cofinite]
    refine (fin.image Place.fin).subset ?_
    rintro (_|v) hv
    · exact (hv (Subgroup.one_mem _)).elim
    · refine ⟨v,?_,rfl⟩
      exact fun e => hv (show u v ∈ (Place.fin v).subgroup by rw [e]; exact one_mem _)
  let X : Idele F := ⟨x,hx⟩
  obtain ⟨y,hy,_,⟨a,rfl⟩,he⟩ := Subgroup.mem_sup.mp (h X)
  refine ⟨a,fun v hv => ?_⟩
  have hn := (Place.mem_subgroup_fin v _).mp (mem_level.mp hy (.fin v) hv)
  have hu : u v ^ n = y (.fin v) * diag a (.fin v) :=
    congrArg (fun t : Idele F => t (.fin v)) he.symm
  rw [← norm_pow,← Units.val_pow_eq_pow_val,hu,Units.val_mul,norm_mul,hn,one_mul,diag_apply_val,Place.norm_algebraMap]
  rfl

end Match

namespace Kummer
open Selmer.Primitive Selmer.Bar Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [NeZero p]
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

theorem target (hn : ¬ℓ ∣ p)
    {a : GK K → ZMod p} {b : localGal K ι → ZMod p} (hb : LC₁ (𝓝) b)
    (d : s1 ((tateLine K p).comp (resK K ι)) b = 0)
    (he : ∀ g : localGal K ι, g.val ∈ inertia ℓ → b g = a (resK K ι g)) :
    ∃ u : (Place.fin (finPlace K ι)).Completionˣ,
      ∀ (n : ℕ) (t : Kˣ), (finPlace K ι).abv t = ‖u.val‖ ^ n →
        ∀ i ∈ inertiaAt K ι, cocycle p t i = n • a i := by
  obtain ⟨u,hu⟩ := match_inertia ι hn hb d
  refine ⟨u,fun n t ht => ?_⟩
  rw [abv_finPlace] at ht
  rintro _ ⟨g,hg,rfl⟩
  rw [hu n t ht g hg,he g hg]

theorem trivial_at (v : FinPlace K) (hn : ¬v.resPrime.val ∣ p)
    (a : Kˣ) (ha : v.abv a = 1) : ∀ i ∈ inertiaGroup v, cocycle p a i = 0 := by
  have he : (finPlace K (pointAt v)).abv a = 1 := by rwa [finPlace_pointAt]
  rw [abv_finPlace] at he
  rintro _ ⟨g,hg,rfl⟩
  exact trivial_of_unit p a (pointAt v) hn he g hg

end Kummer
end ECPoints.Global

#print axioms ECPoints.Global.match_units
