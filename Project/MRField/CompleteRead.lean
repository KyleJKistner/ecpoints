import MRField.Poles
import MRField.Arch
import MRField.Cyclic

/-! # The unit letter and one uniformizer value determine the whole local character -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField
open scoped Classical
namespace Ray
variable {K : Type} [Field K] [NumberField K] {S : Finset (FinPlace K)}
    {v : FinPlace K} {α : Kˣ} {ψ ψ' : Hecke K}

theorem component_determined (h : Pole S v α)
    (he : reading v ψ = reading v ψ') (hl : label v α ψ = label v α ψ') :
    ∀ x, (ψ / ψ').component v.place x = 1 := by
  have hu : (ψ / ψ').Unramified v := by
    have : reading v (ψ / ψ') = 1 := by rw [map_div,he,div_self']
    simpa [Cond.mem_ram] using silent.mp this
  have h₁ : (ψ / ψ').euler v = 1 := by
    have h₂ : label v α (ψ / ψ') = 1 := by
      rw [label_apply,Hecke.component_div,CFT.Char.div_apply]
      exact (div_eq_one_iff_eq ((ψ'.component v.place).ne_zero _)).mpr hl
    rwa [label_apply,hu.component_eq,h.normalized,zpow_one] at h₂
  intro x
  rw [hu.component_eq,h₁,one_zpow]

variable {k : Type} [Field k] [NumberField k] {r : Nat.Primes}
    (ι : qbar →+* Qpbar r.val) {χ χ' : Character k}

theorem determined_at {S : Finset (FinPlace (Arch.number k))}
    {v : FinPlace (Arch.number k)} {α : (Arch.number k)ˣ}
    (hv : finPlace (Arch.number k) ι = v)
    (h : Pole S v α)
    (he : reading v (Arch.idele k χ) = reading v (Arch.idele k χ'))
    (hl : label v α (Arch.idele k χ) = label v α (Arch.idele k χ'))
    (g : localGal (Arch.number k) ι) :
    χ ((Arch.group k).symm (resK (Arch.number k) ι g)) =
    χ' ((Arch.group k).symm (resK (Arch.number k) ι g)) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  subst v
  have ht := ((GalChar.match_hecke (Arch.marks k χ)).div
    (GalChar.match_hecke (Arch.marks k χ'))).localInfo ι
  obtain ⟨x,hx⟩ := ht.decomposition.le ⟨g,rfl⟩
  exact (div_eq_one_iff_eq (χ'.ne_zero _)).mp (hx.symm.trans (component_determined h he hl x))

end Ray
end MRField
#print axioms MRField.Ray.determined_at
