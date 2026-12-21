import Bridge.HaarFiniteSupport
import Bridge.PowerLocalDepthLift
/-!
# Exact cost of the wild coordinate

Each possible local character determines a fixed p-power cost. The
tame product is coprime to this cost, and their product divides every
modulus of the resulting global character.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter ECPoints.PowerLocal.ConductorDepth
open scoped Classical Topology

variable {G : Type} [CommGroup G] {X : ℝ}

variable {p : Nat.Primes} {n : ℕ}

abbrev Choices (p : Nat.Primes) (n : ℕ) (G : Type) [CommGroup G] :=
  (ZMod (p.val ^ (n+1)))ˣ →* G

instance choicesFintype [Fintype G] : Fintype (Choices p n G) := by
  letI : NeZero (p.val^(n+1)) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  exact Fintype.ofInjective
    (DFunLike.coe : Choices p n G → ((ZMod (p.val ^ (n+1)))ˣ → G))
    DFunLike.coe_injective

variable (w : Choices p n G)

def wild : GQ →* G := w.comp (Wild.modPower p n)

theorem wild_lc : IsLocallyConstant (wild w) := (Wild.modPower_lc p n).comp w

theorem wild_away (q : Nat.Primes) (h : p ≠ q) (i : GLoc q) (hi : i ∈ inertia q) :
    wild w (loc q i) = 1 := by
  rw [wild,MonoidHom.comp_apply,Wild.away p n h hi,map_one]

theorem wild_bound : ∃ k, AtDepth p (wild w) k := by
  refine ⟨n+1,fun i _ hi => ?_⟩
  change Wild.modPower p n (loc p i) = 1 at hi
  rw [wild,MonoidHom.comp_apply,hi,map_one]

def cost : ℕ := p.val ^ depth p (wild w) (wild_bound w)

theorem cost_pos : 0 < cost w := pow_pos p.property.pos _

theorem cost_real_pos : 0 < (cost w : ℝ) := Nat.cast_pos.mpr (cost_pos w)

theorem wild_kernel {m : ℕ} (hd : cost w ∣ m) :
    (cyclotomicSubfield m).fixingSubgroup ≤ (wild w).ker :=
  fixing_le_ker_of_away p (wild w) (wild_bound w) (wild_lc w) (wild_away w) hd

theorem cost_dvd {w : Choices p n G} {f : GQ →* G} {m : ℕ} (h : Admits f m)
    (he : ∀ i ∈ inertia p, wild w (loc p i) = f (loc p i)) : cost w ∣ m := by
  have h' : ∃ k, AtDepth p f k := ⟨_,atDepth_factorization p f h.1 h.2⟩
  unfold cost
  rw [depth_eq_of_inertia_eq p (wild w) (wild_bound w) f h' he]
  exact pow_depth_dvd p f h' h.1 h.2

variable [Fintype G] (x : Sample G {p} X)

theorem prime_out : p.val ∉ x.1.val.primeFactors := by
  intro hp
  exact (label_mem x ⟨p.val,hp⟩).1 (Finset.mem_singleton.mpr rfl)

def combine : GQ →* G := (wild w) * (assemble x)

theorem combine_lc : IsLocallyConstant (combine w x) :=
  (wild_lc w).mul (assemble_lc x)

theorem combine_wild (i : GLoc p) (hi : i ∈ inertia p) :
    combine w x (loc p i) = wild w (loc p i) := by
  rw [combine,MonoidHom.mul_apply,assemble_off x (prime_out x) hi,mul_one]

theorem combine_tame {q : Nat.Primes} (hq : q ≠ p) (i : GLoc q) (hi : i ∈ inertia q) :
    combine w x (loc q i) = assemble x (loc q i) := by
  rw [combine,MonoidHom.mul_apply,wild_away w q hq.symm i hi,one_mul]

theorem combine_read (q : ↥x.1.val.primeFactors) :
    read (combine w x) (prime q) = (x.2 q).val := by
  have h : prime q ≠ p := fun he => (label_mem x q).1 (Finset.mem_singleton.mpr he)
  exact (combine_tame w x h _ (lift_mem _)).trans (assemble_read x q)

theorem combine_admits {m : ℕ} (hm : 0 < m) :
    Admits (combine w x) m ↔ cost w * x.1.val ∣ m := by
  constructor
  · intro h
    have hc : p.val.Coprime x.1.val := p.property.coprime_iff_not_dvd.mpr fun hd =>
      prime_out x (Nat.mem_primeFactors.mpr ⟨p.property,hd,(sample_pos x).ne'⟩)
    refine (hc.pow_left _).mul_dvd_of_dvd_of_dvd
      (cost_dvd (w := w) h (fun i hi => (combine_wild w x i hi).symm)) ?_
    rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp x.1.property).2]
    apply Finset.prod_primes_dvd m (fun _ ha => (Nat.prime_of_mem_primeFactors ha).prime)
    intro a ha
    let q : ↥x.1.val.primeFactors := ⟨a,ha⟩
    by_contra hd
    exact (data x q).1 ((combine_read w x q).symm.trans
      (read_of_missing_factor h.1 h.2 (prime q)
        (fun he => hd (Nat.dvd_of_mem_primeFactors he))))
  · intro h
    refine ⟨hm,fun g hg => ?_⟩
    have hw := MonoidHom.mem_ker.mp (wild_kernel w (dvd_of_mul_right_dvd h) hg)
    rw [MonoidHom.mem_ker,combine,MonoidHom.mul_apply,hw,one_mul,assemble,
      MonoidHom.finsetProd_apply]
    refine Finset.prod_eq_one (fun q _ => ?_)
    rw [single,MonoidHom.comp_apply,CyclFix.prime (prime q)
      (dvd_trans (Nat.dvd_of_mem_primeFactors q.property) (dvd_of_mul_left_dvd h)) hg,map_one]

theorem combine_surjective (hx : Full x) : Surjective (combine w x) :=
  full_surjective hx (combine w x)
    (fun q => ⟨loc (prime q) (lift (prime q)),combine_read w x q⟩)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.combine_admits
#print axioms ECPoints.Conductor.HaarFinite.Tame.combine_surjective
