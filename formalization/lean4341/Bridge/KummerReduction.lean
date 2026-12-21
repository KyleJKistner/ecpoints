import Bridge.TorsionLang
import Bridge.UnramifiedFrobenius
import Bridge.Ramification

/-!
# Reduction on all geometric points over the local algebraic closure

A change of variables defined over the base local field identifies the
curve with a good integral model. Use Reef's reduction, inertia and
Frobenius formulas on that model. The finite-level Lang argument then
constructs inertia-fixed division primitives on p-primary torsion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar ContinuousFibre ResidualRows KummerPreimage
open WeierstrassCurve Function Filter Module
open ECPoints.Local
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

section Model
variable {q} {W : WeierstrassCurve ℤ_[q]}

/-- The reduction map on all local geometric points. -/
theorem local_reduction (h : Hosts E W) [(shoal W).IsElliptic] :
    ∃ r : localGeom E q →+ Pt (isle W),
      Reduction.Detects q r ∧
      (∀ g ∈ inertia q, ∀ x, r (localAction E q g x) = r x) ∧
      ∀ x, r (localAction E q (frob q) x) = Island.fr (shoal W) (kL q) (r x) := by
  obtain ⟨c,hc⟩ := h
  let d := c.map (algebraMap _ (QL q))
  have hd : d • spread E (QL q) = gulf W := by
    rw [← pond_gulf, ← hc, ← map_variableChange, spread_map]
  let e := Pt.change d hd
  have pass (g : GLoc q) (x : localGeom E q) :
      ride g (e x) = e (localAction E q g x) := by
    have hg : RingHom.comp (g : QL q →+* QL q) (algebraMap ℚ_[q] (QL q)) = algebraMap _ _ :=
      DFunLike.ext _ _ g.commutes
    apply Pt.map_change
    unfold d
    rw [VariableChange.map_map,hg]
  let t := sea W
  refine ⟨t.reduce.comp e.toAddMonoidHom,?_,?_,?_⟩
  · intro x m hm hx hr
    apply e.injective
    rw [map_zero]
    apply t.reduce_inj (n := m) ((CharP.cast_eq_zero_iff (kL q) q.val m).not.mpr hm)
    · rw [← map_nsmul, hx, map_zero]
    · exact smul_zero _
    · rw [map_zero]
      exact hr
  · intro g hg x
    change t.reduce (e (localAction E q g x)) = t.reduce (e x)
    rw [← pass]
    exact (t.spec_reduce _).unique (spec_inertia hg (t.spec_reduce (e x)))
  · intro x
    change t.reduce (e (localAction E q (frob q) x)) = _
    rw [← pass]
    exact (t.spec_reduce _).unique (spec_frob (t.spec_reduce (e x)))

/-- Fixed points in the geometric special fibre form a finite set. -/
def residueFixed (W : WeierstrassCurve ℤ_[q]) : AddSubgroup (Pt (isle W)) :=
  (Island.fr (shoal W) (kL q) - AddMonoidHom.id _).ker

theorem mem_residueFixed (W : WeierstrassCurve ℤ_[q]) (x : Pt (isle W)) :
    x ∈ residueFixed W ↔ Island.fr (shoal W) (kL q) x = x := sub_eq_zero

theorem finite_residueFixed (W : WeierstrassCurve ℤ_[q]) : Finite (residueFixed W) := by
  let s : Set (Pt (isle W)) := {x | x ∈ residueFixed W}
  suffices h : s.Finite from h.to_subtype
  exact (Island.plus_finite (shoal W) (kL q)).subset
    (fun x hx => (mem_residueFixed W x).mp hx)

/-- The fixed geometric points of Frobenius are exactly the points of
the special curve over its prime field. -/
def residueEquiv (W : WeierstrassCurve ℤ_[q]) :
    Pt (shoal W) ≃+ residueFixed W := by
  let f : Pt (shoal W) →+ Pt (isle W) := Pt.map (surf q (kL q)) rfl
  have iff (x : Pt (isle W)) : x ∈ residueFixed W ↔ x ∈ Set.range f := by
    rw [mem_residueFixed]
    exact Set.ext_iff.mp (Island.plus_range (shoal W) (kL q)) x
  let g := f.codRestrict (residueFixed W) (fun x => (iff _).mpr ⟨x,rfl⟩)
  refine AddEquiv.ofBijective g ⟨?_,?_⟩
  · intro x y h
    exact (show Injective f from Pt.map_injective _ _) (congrArg Subtype.val h)
  · intro s
    obtain ⟨x,h⟩ := (iff _).mp s.property
    exact ⟨x,Subtype.ext h⟩

theorem residue_characteristic (hne : q ≠ p) (n : ℕ) : ¬ q.val ∣ p.val ^ n := by
  intro h
  exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp
    (q.property.dvd_of_dvd_pow h)))

/-- A Frobenius-difference primitive for any p-primary geometric point.
The bound on the torsion level is uniform in the point. -/
theorem local_lang_bound (h : Hosts E W) [(shoal W).IsElliptic] (hne : q ≠ p)
    (m : ℕ) (x : localGeom E q) (hx : p.val ^ m • x = 0) :
    ∃ y : localGeom E q, localAction E q (frob q) y - y = x ∧
      p.val ^ (m + padicValNat p.val (Nat.card (residueFixed W))) • y = 0 := by
  obtain ⟨r,det,_,fr⟩ := local_reduction E h
  apply Points.torsion_lang (localAction E q (frob q)) r (residueFixed W) p.property
    (Reef.geometry.fibrous _) (finite_residueFixed W) _ _ m x hx
  · intro y hy
    exact (mem_residueFixed W _).mpr ((fr y).symm.trans (congrArg r hy))
  · exact fun y n => det y _ (residue_characteristic p hne n)
end Model


/-- At good reduction prime-to-q division of an inertia-fixed point
preserves inertia invariance, including for points defined only locally. -/
theorem local_inertial_division (hq : Ramification.Good E q)
    (m : ℕ) (hm : ¬q.val ∣ m) (g : GLoc q) (hg : g ∈ inertia q)
    (y : localGeom E q) (hy : localAction E q g (m • y) = m • y) :
    localAction E q g y = y := by
  obtain ⟨W,hW,hgood⟩ := hq
  obtain ⟨r,det,hi,_⟩ := local_reduction E hW
  apply sub_eq_zero.mp
  apply det _ m hm
  · rw [smul_sub, ← map_nsmul, hy, sub_self]
  · rw [map_sub, hi g hg, sub_self]

theorem local_power_inertia (hne : q ≠ p) (hq : Ramification.Good E q)
    (n : ℕ) (y : localGeom E q) (hy : p.val ^ n • y = 0) :
    ∀ g ∈ inertia q, localAction E q g y = y := by
  intro g hg
  exact local_inertial_division E q hq _ (residue_characteristic p hne n) g hg y
    (by rw [hy,map_zero])

/-- On p-primary points the Frobenius difference is onto, with an
inertia-fixed primitive of p-power order. -/
theorem local_lang (hne : q ≠ p) (hq : Ramification.Good E q)
    (m : ℕ) (x : localGeom E q) (hx : p.val ^ m • x = 0) :
    ∃ y : localGeom E q, localAction E q (frob q) y - y = x ∧
      (∀ i ∈ inertia q, localAction E q i y = y) ∧ ∃ n : ℕ, p.val ^ n • y = 0 := by
  obtain ⟨W,hW,hgood⟩ := hq
  obtain ⟨y,hy,ht⟩ := local_lang_bound E p hW hne m x hx
  exact ⟨y,hy,local_power_inertia E p q hne ⟨W,hW,hgood⟩ _ y ht,_,ht⟩

/-- Good reduction holds away from finitely many primes for this model criterion. -/
theorem good_cofinite : ∀ᶠ s : Nat.Primes in cofinite, Ramification.Good E s := by
  obtain ⟨A,hA,_⟩ := Pier.exists_atlas E
  filter_upwards [A.often] with s hs
  obtain ⟨W,hh,_,t⟩ := hA s
  refine ⟨W,hh,?_⟩
  rcases t with ⟨he,_⟩ | ⟨_,_,hn,_⟩ | ⟨_,hn,_⟩
  · exact he
  · exact (hn hs).elim
  · exact (hn hs).elim

#print axioms local_reduction
#print axioms finite_residueFixed
#print axioms residueEquiv
#print axioms local_lang_bound
#print axioms local_inertial_division
#print axioms local_power_inertia
#print axioms local_lang
#print axioms good_cofinite
end ECPoints.Curve
