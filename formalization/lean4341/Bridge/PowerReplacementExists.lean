import Bridge.PowerReplacementOrientation
import Bridge.PowerReplacementSilent

/-!
# Quiet auxiliary characters realizing arbitrary simultaneous shifts

For any finite B, even containing p, prescribe all values at the
distinguished arithmetic Frobenius lifts. Infinitely many single-prime
conductors work. The auxiliary marking has full inertia at its own
prime and is unramified everywhere else.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (d : ℕ) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
variable (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val^(d+1))))

variable (n : ℕ) (hd : d ≤ n)

include odd hi hd in
theorem silent_lift :
    ∃ g : North.GQ, level p n g = 1 ∧ Silent E p g ∧
      ∀ i : B, g (Mode.root p (d+1) i.val) =
        North.zeta (M) ^ (z i).toAdd.val * Mode.root p (d+1) i.val := by
  obtain ⟨g,hg,hs⟩ := silent_labels E p n odd hi (d+1) (Nat.succ_le_succ hd) B
    (fun i => Kummer.encode (M) (z i))
  have hlev : level p n g.val = 1 := by
    have h : g.val ∈ (cut (level p n)).fixingSubgroup := g.property
    rwa [cut_fixing _ (level_lc p n),MonoidHom.mem_ker] at h
  refine ⟨g.val,hlev,hs,?_⟩
  intro i
  have h := Kummer.labels_apply p n (d+1) (Nat.succ_le_succ hd) B g i
  rw [hg] at h
  exact (div_eq_iff (nonzero (Mode.root_pow p (d+1) i.val))).mp h.symm

include odd hi hd in
theorem frequently_oriented :
    ∃ᶠ q : Nat.Primes in cofinite, q ∉ B ∧ Quiet E p q ∧ p.val ^ (n+1) ∣ q.val-1 ∧
      ∃ (split : (M) ∣ q.val-1) (b : (ZMod (M))ˣ),
        ∀ i : B, oriented split b (Frob i.val) = z i := by
  obtain ⟨g,hg,hs,hz⟩ := silent_lift E p d odd hi B z n hd
  have ht : North.cycl₁ p g = 1 := by rw [← level_mod p n,hg,map_one]
  have h : ∀ᶠ x in 𝓝 g, level p n x = 1 ∧ ∀ i : B, x (Mode.root p (d+1) i.val) =
      North.zeta (M) ^ (z i).toAdd.val * Mode.root p (d+1) i.val := by
    apply Eventually.and
    · exact ((IsLocallyConstant.iff_eventually_eq _).mp (level_lc p n) _).mono
        (fun _ e => e.trans hg)
    exact eventually_all.mpr fun i => (eventually_eval ℚ g _).mono (fun _ e => e.trans (hz i))
  apply (frequently_test E p B.finite_toSet g hs ht h).mono
  rintro q ⟨hq,hquiet,_,a,⟨hlev,he⟩,_⟩
  rw [map_mul,map_mul,map_inv,mul_comm (level p n a)⁻¹,mul_assoc,inv_mul_cancel,mul_one] at hlev
  have hq' := (level_frob p n hquiet.away).mp hlev
  have split : (M) ∣ q.val-1 := (pow_dvd_pow p.val (Nat.succ_le_succ hd)).trans hq'
  refine ⟨hq,hquiet,hq',split,(level p d a)⁻¹,?_⟩
  intro i
  exact conjugate p d split a (Mode.root_pow p _ i.val)
    (fun e => hq (e ▸ i.property)) (z i) (he i)

/-- Full degree at one quiet prime, prescribed unramified values on B. -/
structure Auxiliary (q : Nat.Primes) (β : GQ →* (C)) : Prop where
  fresh : q ∉ B
  quiet : Quiet E p q
  constant : IsLocallyConstant β
  away : Unramified {q} β
  full : ∀ x : (C), ∃ g ∈ inertia q, β (North.loc q g) = x
  value : ∀ i : B, β (Frob i.val) = z i

include odd hi hd in
theorem frequently_auxiliary_at :
    ∃ᶠ q : Nat.Primes in cofinite, p.val ^ (n+1) ∣ q.val-1 ∧
      ∃ β : GQ →* (C), Auxiliary E p d B z q β := by
  apply (frequently_oriented E p d odd hi B z n hd).mono
  rintro q ⟨hq,hquiet,hle,split,b,hz⟩
  exact ⟨hle,oriented split b,hq,hquiet,oriented_lc split b,oriented_away split b,
    oriented_full split b,hz⟩

include odd hi in
theorem frequently_auxiliary :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ β : GQ →* (C), Auxiliary E p d B z q β :=
  (frequently_auxiliary_at E p d odd hi B z d le_rfl).mono (fun _ h => h.2)

end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.silent_lift
#print axioms ECPoints.PowerLocal.Replacement.frequently_oriented
#print axioms ECPoints.PowerLocal.Replacement.frequently_auxiliary_at
#print axioms ECPoints.PowerLocal.Replacement.frequently_auxiliary
