import Selmer.WeilLocalTransfer
import Selmer.KummerPreimage

/-!
# Weil orthogonality on the untwisted coordinates

At each precision the coordinates take values in the untwisted torsion
module. Their compatibility with projections on geometric points gives
continuity, equivariance and the finite Kummer condition. Orthogonality
is required only for the finite local Tate invariant of the untwisted
module. The coefficient expansion includes all off-diagonal cups.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage FibreSubgroup

section Discrete
variable {D A W C : Type*} [Group D] [CommRing A] [StarRing A]
  [AddCommGroup W] [Module A W] [AddCommGroup C]
  {M : D → Filter D} {F : Translation.Form A W} {U : D →* Module.End A W}
  {ψ : D →* A} {J : D →* AddMonoid.End C}

/-- At uniformizer zero our scalar group uses the discrete topology. -/
def finiteCup (sim : ∀ g x y, F.pair (U g x) (U g y) = ψ g * F.pair x y)
    (act : LC₁ M U) (x y : cycles U M) : cycles₂ 0 ψ M := by
  refine ⟨cup11 F U x.val y.val,?_,Active.cup_closed sim x.property.2 y.property.2⟩
  intro g h m
  refine ⟨_,inter_mem (act g) (x.property.1 g),_,y.property.1 h,?_⟩
  intro a ha b hb
  rw [cup11,cup11,show U a = U g from ha.1,
    show x.val a = x.val g from ha.2,show y.val b = y.val h from hb,sub_self]
  exact dvd_zero _

/-- Finite local Tate duality data on the untwisted elliptic curve.
The isotropy hypothesis is an equality of scalar invariants on its
geometric Kummer kernel. -/
structure Weil (M : D → Filter D) (F : Translation.Form A W) (ψ : D →* A)
    (E : Embedding U J) where
  sim : ∀ g x y, F.pair (U g x) (U g y) = ψ g * F.pair x y
  act : LC₁ M U
  inv : H₂ 0 ψ M →ₗ[A] A
  inj : Function.Injective inv
  orthogonal : ∀ x y : cycles U M, Principal J (E.i ∘ x.val) → Principal J (E.i ∘ y.val) →
    inv ((boundaries₂ 0 ψ M).mkQ (finiteCup sim act x y)) = 0

namespace Weil
variable {E : Embedding U J} (d : Weil M F ψ E)

include d in
theorem exact (x y : cycles U M)
    (hx : Principal J (E.i ∘ x.val)) (hy : Principal J (E.i ∘ y.val)) :
    ∃ b, LC₁ M b ∧ s1 ψ b = cup11 F U x.val y.val := by
  obtain ⟨b,hb,eq⟩ := (class_zero (finiteCup d.sim d.act x y)).mp
    (d.inj ((d.orthogonal x y hx hy).trans (map_zero d.inv).symm))
  refine ⟨b,?_,eq⟩
  intro g
  apply (hb g 1).mono
  rintro a ⟨z,hz⟩
  exact sub_eq_zero.mp (by simpa only [pow_one,zero_smul] using hz)

end Weil
end Discrete

section Sums
variable {D A S K : Type*} [Group D] [CommRing A] [CommRing S] [Fintype K]
  {M : D → Filter D} {ψ : D →* A} {σ : D →* S}

/-- Extend scalar primitives and take a bilinear combination. -/
theorem combine (ι : A →+* S) (char : ∀ g, ι (ψ g) = σ g) (c : K → K → S)
    (w : K → K → D → D → A)
    (ex : ∀ i j, ∃ b, LC₁ M b ∧ s1 ψ b = w i j) :
    ∃ b, LC₁ M b ∧ s1 σ b = fun g h => ∑ i, ∑ j, c i j * ι (w i j g h) := by
  choose a ha da using ex
  let u (i j : K) : D → S := ι ∘ a i j
  have hu (i j : K) : u i j ∈ c1 S S M := fun g =>
    (ha i j g).mono fun _ h => congrArg ι h
  have du (i j : K) : differential₁ σ (u i j) = fun g h => ι (w i j g h) := by
    funext g h
    change s1 σ (u i j) g h = _
    rw [← da]
    simp only [s1,u,Function.comp_apply,map_add,map_sub,map_mul,char]
  refine ⟨∑ i, ∑ j, c i j • u i j,
    (c1 S S M).sum_mem fun i _ => (c1 S S M).sum_mem fun j _ =>
      (c1 S S M).smul_mem _ (hu i j),?_⟩
  change differential₁ σ (∑ i, ∑ j, c i j • u i j) = _
  rw [map_sum]
  funext g h
  simp only [map_sum,map_smul,du,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/-- In a cyclotomic lattice basis the coefficients are the products
of the basis elements with the conjugates of the second basis elements. -/
theorem expand_pair {T V W R : Type*} [CommRing R] [StarRing R] [StarRing S] [StarRing A]
    [AddCommGroup T] [Module R T] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module A W]
    (f : Translation.Form R T) (f' : Translation.Form S V) (F : Translation.Form A W)
    (ρ : R →+* S) (ι : A →+* S) (p : T → V) (i : W → V)
    (w : K → T →+ W) (e : K → S)
    (pair : ∀ x y, ρ (f.pair x y) = f'.pair (p x) (p y))
    (base : ∀ x y, f'.pair (i x) (i y) = ι (F.pair x y))
    (basis : ∀ t, p t = ∑ j, e j • i (w j t)) (x y : T) :
    ρ (f.pair x y) = ∑ j, ∑ l, (e j * star (e l)) * ι (F.pair (w j x) (w l y)) := by
  rw [pair,basis,basis,Active.sum_left]
  simp only [Active.sum_right,f'.smul,f'.smul_right,base,mul_assoc,Finset.mul_sum]

end Sums

variable {R T G A : Type*} [CommRing R] [StarRing R] [AddCommGroup T] [Module R T]
  [Group G] [AddCommGroup A] {π : R} {L : G →* Module.End R T}
  {N : G → Filter G} {M : G →* AddMonoid.End A}
  {D : Subgroup G} {f : Translation.Form R T} {χ : G →* R}
  {W : Tower π L N M} {m : ℕ}

/-- A finite coefficient level on the splitting group. We can take
different levels of the two cofinal towers. The map on geometric
points can incorporate the transition from π-power to p-power torsion. -/
structure Layer (W : Tower π L N M) (D : Subgroup G)
    (f : Translation.Form R T) (χ : G →* R) (m : ℕ) where
  S : Type*
  [ringS : CommRing S]
  ρ : R →+* S
  onto : Function.Surjective ρ
  kill : ∃ l : ℕ, ρ (π ^ l) = 0
  ker : ∀ x, ρ x = 0 → π ^ m ∣ x
  B : Type*
  [ringB : CommRing B]
  [starB : StarRing B]
  ι : B →+* S
  ψ : D →* B
  char : ∀ g : D, ι (ψ g) = ρ (χ g.val)
  C : Type*
  [groupC : AddCommGroup C]
  J : D →* AddMonoid.End C
  V : Type*
  [groupV : AddCommGroup V]
  [modV : Module B V]
  U : D →* Module.End B V
  E : Embedding U J
  F : Translation.Form B V
  tate : Weil (induced N D) F ψ E
  K : Type*
  [finiteK : Fintype K]
  n : ℕ
  coord : K → T →+ V
  geom : K → A →+ C
  equiv : ∀ i (g : D) a, geom i (M g.val a) = J g (geom i a)
  identify : ∀ i t, E.i (coord i t) = geom i (W.t n t)
  coeff : K → K → S
  pair : ∀ x y, ρ (f.pair x y) = ∑ i, ∑ j, coeff i j * ι (F.pair (coord i x) (coord j y))

attribute [instance] Layer.ringS Layer.ringB Layer.starB Layer.groupC Layer.groupV
  Layer.modV Layer.finiteK

namespace Layer
variable (d : Layer W D f χ m)

theorem action (i : d.K) (g : D) (t : T) :
    d.coord i (L g.val t) = d.U g (d.coord i t) := by
  apply d.E.injective
  rw [d.E.act,d.identify,d.identify,W.act,d.equiv]

theorem killed (i : d.K) (t : T) : d.coord i (π ^ d.n • t) = 0 := by
  apply d.E.injective
  rw [d.identify,(W.kernel _ _).mpr ⟨t,rfl⟩,map_zero,map_zero]

/-- Restrict and project a continuous integral cocycle. -/
def restrict (i : d.K) (x : Z π L N) : cycles d.U (induced N D) := by
  refine ⟨fun g => d.coord i (x.val g.val),?_,?_⟩
  · intro g
    have t : Tendsto (fun g : D => g.val) (induced N D g) (N g.val) := tendsto_comap
    apply (t.eventually (x.property.1 g.val d.n)).mono
    rintro h ⟨a,ha⟩
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((congrArg (d.coord i) ha).trans
      (d.killed i a)))
  · have dx : d1 L x.val = 0 := x.property.2
    change d1 d.U _ = 0
    funext g h
    have e := congrArg (d.coord i) (congrFun (congrFun dx g.val) h.val)
    simpa only [d1,map_sub,map_add,d.action,Subgroup.coe_mul,Pi.zero_apply,map_zero] using e

theorem kummer (i : d.K) (x : Z π L N) (hx : Principal M (W.t d.n ∘ x.val)) :
    Principal d.J (d.E.i ∘ (d.restrict i x).val) := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨d.geom i a,?_⟩
  funext g
  change d.J g (d.geom i a) - d.geom i a = d.E.i (d.coord i (x.val g.val))
  rw [← d.equiv,← map_sub,d.identify]
  exact congrArg (d.geom i) (congrFun ha g.val)

/-- All mixed coordinate cups are needed, including distinct indices.
This is a primitive on the subgroup, derived at the chosen precision. -/
theorem primitive (x y : Z π L N)
    (hx : Principal M (W.t d.n ∘ x.val)) (hy : Principal M (W.t d.n ∘ y.val)) :
    ∃ b, LC₁ (induced N D) b ∧ s1 ((d.ρ.toMonoidHom.comp χ).comp D.subtype) b =
      fun g h => d.ρ (cup11 f L x.val y.val g.val h.val) := by
  let w := fun i j => cup11 d.F d.U (d.restrict i x).val (d.restrict j y).val
  obtain ⟨b,hb,eq⟩ := combine (σ := (d.ρ.toMonoidHom.comp χ).comp D.subtype) d.ι
    d.char d.coeff w (fun i j => d.tate.exact _ _ (d.kummer i x hx) (d.kummer j y hy))
  refine ⟨b,hb,eq.trans ?_⟩
  funext g h
  rw [cup11,d.pair]
  simp only [w,cup11,d.action]
  rfl

end Layer
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.Weil.exact
#print axioms Selmer.WeilLocal.combine
#print axioms Selmer.WeilLocal.expand_pair
#print axioms Selmer.WeilLocal.Layer.action
#print axioms Selmer.WeilLocal.Layer.restrict
#print axioms Selmer.WeilLocal.Layer.kummer
#print axioms Selmer.WeilLocal.Layer.primitive
