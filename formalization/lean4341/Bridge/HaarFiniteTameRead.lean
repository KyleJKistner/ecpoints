import Bridge.HaarFiniteKW
import Bridge.HaarFiniteMarked
import Bridge.ConductorCyclotomic

/-!
# Coordinates for arbitrary tame characters

At q read the value on an inertia lift of a residue-unit generator.
This is a single element of the target group even for maps which
are not surjective. The inverse construction multiplies the factors
of a conductor tuple, preserving each individual inertia label.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ}

def lift (q : Nat.Primes) : GLoc q :=
  (North.cycl₁_onto_inertia q (primeUnitGen q)).choose

theorem lift_mem (q : Nat.Primes) : lift q ∈ inertia q :=
  (North.cycl₁_onto_inertia q (primeUnitGen q)).choose_spec.1

theorem lift_apply (q : Nat.Primes) : cycl₁ q (loc q (lift q)) = primeUnitGen q :=
  (North.cycl₁_onto_inertia q (primeUnitGen q)).choose_spec.2

def read (f : GQ →* G) (q : Nat.Primes) := f (loc q (lift q))

theorem read_tame (p q : Nat.Primes) (hne : q ≠ p) (hG : IsPGroup p.val G)
    (f : GQ →* G) (lc : IsLocallyConstant f) :
    orderOf (read f q) ∣ q.val - 1 := by
  obtain ⟨t,ht,_⟩ := TameCycl.factor p q hne hG f lc
  have e := ht (lift q) (lift_mem q)
  rw [lift_apply] at e
  rw [read,← e]
  exact (primeHomEquiv G q t).property

theorem same_on_inertia (p q : Nat.Primes) (hne : q ≠ p) (hG : IsPGroup p.val G)
    {f g : GQ →* G} (lf : IsLocallyConstant f) (lg : IsLocallyConstant g)
    (he : read f q = read g q) :
    ∀ i ∈ inertia q, f (loc q i) = g (loc q i) := by
  obtain ⟨t,ht,_⟩ := TameCycl.factor p q hne hG f lf
  obtain ⟨v,hv,_⟩ := TameCycl.factor p q hne hG g lg
  have eq : t = v := by
    apply (primeHomEquiv G q).injective
    apply Subtype.ext
    rw [primeHomEquiv_apply,primeHomEquiv_apply,← lift_apply,ht _ (lift_mem q),hv _ (lift_mem q)]
    exact he
  intro i hi
  rw [← ht i hi, ← hv i hi,eq]

omit [Fintype G] in
theorem read_of_missing_factor {m : ℕ} (hm : 0 < m) {f : GQ →* G}
    (hker : (cyclotomicSubfield m).fixingSubgroup ≤ f.ker) (q : Nat.Primes)
    (hq : q.val ∉ m.primeFactors) : read f q = 1 := by
  rw [← ker_cyclModMap_eq_fixingSubgroup hm] at hker
  exact MonoidHom.mem_ker.mp
    (hker (MonoidHom.mem_ker.mpr
      (cyclModMap_loc_inertia_eq_one_of_not_mem m hq (lift_mem q))))

variable (x : Sample G S X)

theorem data (q : ↥x.1.val.primeFactors) :
    (x.2 q).val ≠ 1 ∧ orderOf (x.2 q).val ∣ (prime q).val - 1 :=
  (Finset.mem_filter.mp (label_mem x q).2).2

def localFactor (q : ↥x.1.val.primeFactors) : (ZMod (prime q).val)ˣ →* G :=
  (primeHomEquiv G (prime q)).symm ⟨(x.2 q).val,(data x q).2⟩

theorem localFactor_gen (q : ↥x.1.val.primeFactors) :
    localFactor x q (primeUnitGen (prime q)) = (x.2 q).val :=
  congrArg Subtype.val ((primeHomEquiv G (prime q)).apply_symm_apply
    ⟨(x.2 q).val,(data x q).2⟩)

def single (q : ↥x.1.val.primeFactors) : GQ →* G :=
  (localFactor x q).comp (cycl₁ (prime q))

def assemble : GQ →* G := ∏ q, single x q

theorem assemble_lc : IsLocallyConstant (assemble x) :=
  Patching.product_lc (single x) (fun q =>
    ((IsLocallyConstant.iff_continuous _).mpr (continuous_cycl₁ (prime q))).comp
      (localFactor x q)) Finset.univ

theorem single_away (q : ↥x.1.val.primeFactors) {r : Nat.Primes} (hne : prime q ≠ r)
    {i : GLoc r} (hi : i ∈ inertia r) : single x q (loc r i) = 1 := by
  rw [single,MonoidHom.comp_apply,North.cycl₁_unram hne hi,map_one]

theorem assemble_read (q : ↥x.1.val.primeFactors) :
    read (assemble x) (prime q) = (x.2 q).val := by
  rw [read,assemble,MonoidHom.finsetProd_apply]
  rw [Finset.prod_eq_single_of_mem q (Finset.mem_univ q) (fun r _ h =>
    single_away x r (r := prime q) (fun he => h (Subtype.ext
      (congrArg (fun a : Nat.Primes => a.val) he))) (lift_mem (prime q)))]
  rw [single,MonoidHom.comp_apply,lift_apply,localFactor_gen]

theorem assemble_off {r : Nat.Primes} (hr : r.val ∉ x.1.val.primeFactors)
    {i : GLoc r} (hi : i ∈ inertia r) : assemble x (loc r i) = 1 := by
  rw [assemble,MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one (fun q _ => single_away x q ?_ hi)
  intro h
  exact hr ((congrArg Subtype.val h : q.val = r.val) ▸ q.property)

theorem assemble_kernel :
    (cyclotomicSubfield x.1.val).fixingSubgroup ≤ (assemble x).ker := by
  intro g hg
  rw [MonoidHom.mem_ker,assemble,MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one (fun q _ => ?_)
  rw [single,MonoidHom.comp_apply,CyclFix.prime (prime q)
    (Nat.dvd_of_mem_primeFactors q.property) hg,map_one]

theorem assemble_support (r : Nat.Primes) :
    read (assemble x) r ≠ 1 ↔ r.val ∈ x.1.val.primeFactors := by
  constructor
  · intro hr
    by_contra hn
    exact hr (assemble_off x hn (lift_mem r))
  · intro hr
    let q : ↥x.1.val.primeFactors := ⟨r.val,hr⟩
    have he : read (assemble x) r = (x.2 q).val := assemble_read x q
    rw [he]
    exact (data x q).1

theorem same_support {y : Sample G S X}
    (h : ∀ r, read (assemble x) r = read (assemble y) r) :
    x.1 = y.1 := by
  have he : x.1.val.primeFactors = y.1.val.primeFactors := by
    ext a
    by_cases ha : a.Prime
    · let r : Nat.Primes := ⟨a,ha⟩
      exact (assemble_support x r).symm.trans (by rw [h]; exact assemble_support y r)
    · exact iff_of_false (fun hx => ha (Nat.prime_of_mem_primeFactors hx))
        (fun hy => ha (Nat.prime_of_mem_primeFactors hy))
  apply Subtype.ext
  rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp x.1.property).2,
    ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp y.1.property).2]
  exact congrArg (fun s : Finset ℕ => ∏ a ∈ s, a) he

theorem assemble_ext {y : Sample G S X}
    (h : ∀ r, read (assemble x) r = read (assemble y) r) : x = y := by
  have he := same_support x h
  obtain ⟨a,v⟩ := x
  obtain ⟨b,w⟩ := y
  change a = b at he
  subst b
  apply congrArg (Sigma.mk a)
  funext q
  apply Subtype.ext
  exact (assemble_read (G := G) (S := S) (X := X) ⟨a,v⟩ q).symm.trans
    ((h (prime q)).trans (assemble_read (G := G) (S := S) (X := X) ⟨a,w⟩ q))

end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.same_on_inertia
#print axioms ECPoints.Conductor.HaarFinite.Tame.read_of_missing_factor
#print axioms ECPoints.Conductor.HaarFinite.Tame.assemble_ext
#print axioms ECPoints.Conductor.HaarFinite.Tame.assemble_kernel
