import MRField.TrialSite
import MRField.SpecialCover

/-! # The projected character, ramification, and decomposition values of each slot -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
open Ambient Orbit
variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (e : Experiment s' c' E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)

theorem projected_order (χ : Character k) (hc : orderOf χ = p^(m+1))
    (hd : d < m+1) :
    orderOf (submark p (m+1) d χ) = p^(d+1) := by
  let n := m+1-(d+1)
  have he : orderOf χ = p^n * p^(d+1) := by
    rw [hc,← pow_add,show n+(d+1) = m+1 by unfold n;omega]
  rw [submark,orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero)
    (show p^n ∣ orderOf χ from ⟨_,he⟩),he,Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

def projected (hj : Sum.inr (j,none) ∈ e.T) (hd : d < m+1) (z : e.Vector) :=
  Character.rotation (projected_order _ (e.exact_order z hj) hd)

theorem projected_lc (z : e.Vector) : IsLocallyConstant (e.projected hj hd z) :=
  Character.locally_constant _

def enabled (V : SAV.AbVar k) (p m d : ℕ)
    (w : Atom (Arch.number k) (p^(m+1))) : Prop :=
  Good V p w.1.resPrime ∧ w.2.val.val ^ (p ^ (m+1-(d+1))) ≠ 1

theorem silent_power (χ : Character k) (w : FinPlace (Arch.number k)) (u : ℕ) :
    w ∉ Cond.ram (Arch.idele k (χ ^ u)) ↔ reading w (Arch.idele k χ) ^ u = 1 := by
  have h : reading w (Arch.idele k (χ ^ u)) = reading w (Arch.idele k χ) ^ u :=
    map_pow ((reading w).comp (Arch.idele k).toMonoidHom) χ u
  exact Ray.silent.symm.trans (iff_of_eq (congrArg (· = 1) h))

theorem enabled_iff (z : e.Vector) (t : e.T) (v : Marked)
    (hv : Ambient.site k v = e.site z t) :
    suitable V (e.projected hj hd z) v ↔ enabled V p m d (z t).val := by
  have he : v.1 = (e.site z t).resPrime :=
    (site_prime (k := k) v).symm.trans (congrArg FinPlace.resPrime hv)
  unfold suitable projected enabled
  conv_lhs => lhs; rw [he]
  rw [Character.rotation_ker,← unramified_at _ v,hv]
  refine and_congr Iff.rfl (not_congr ?_)
  exact (silent_power (e.character z) (e.site z t) (p ^ (m+1-(d+1)))).trans
    (iff_of_eq (congrArg (fun r => r ^ (p ^ (m+1-(d+1))) = 1) (e.unit_read z t)))

theorem projected_at {z u : e.Vector} (t : e.T)
    (ht : z t = u t)
    (hc : label (e.site z t) (e.poleFor t (z t)) (Arch.idele k (e.character z)) =
      label (e.site u t) (e.poleFor t (u t)) (Arch.idele k (e.character u)))
    (v : Marked) (hv : Ambient.site k v = e.site z t) :
    ∀ g ∈ groupAt k v, e.projected hj hd z g = e.projected hj hd u g := by
  have hg : reading (e.site z t) (Arch.idele k (e.character z)) =
      reading (e.site z t) (Arch.idele k (e.character u)) := by
    rw [e.unit_read]
    unfold site
    rw [ht]
    exact (e.unit_read u t).symm
  have hh : e.site u t = e.site z t := by unfold site; rw [ht]
  rw [hh,← ht] at hc
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  apply Subtype.ext
  apply Units.ext
  unfold projected
  rw [Character.rotation_val,Character.rotation_val,submark,submark,Char.pow_apply,Char.pow_apply]
  exact congrArg (fun v : qbar => v ^ (p ^ (m+1-(d+1))))
    (Ray.determined_at v.2 hv (e.is_pole t (z t)) hg hc g)

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.enabled_iff
#print axioms MRField.Sampling.Experiment.projected_at
