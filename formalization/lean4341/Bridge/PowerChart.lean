import Bridge.PowerLattice

/-!
# A higher-order local chart and its rational rank

We keep the point order action separate from completion. The input
lattice can be constructed by PowerLocal.ofChart on an additive copy of
h = p^a blocks. No stability of the lattice under rotation is assumed.
-/
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5600

namespace ECPoints.Global.PowerLocal
open Selmer SwitchRing SwitchRing.Frame Matrix KummerPreimage KummerControl Primitive
open ECPoints.PrimePowerSwitch

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p a d n : ℕ} (C : Cyclo.Data J k n)
  {Γ : Type*} [Group Γ] {H : Type} [Group H] {N : Γ → Filter Γ}
  {E : Type} [AddCommGroup E] [Module C.order E]
  {geom : Γ →* AddMonoid.End E} {j : H →* Γ} {O : H → Filter H}

structure Chart (p a : ℕ) (geom : Γ →* AddMonoid.End E) (j : H →* Γ) (O : H → Filter H)
    (d : ℕ) where
  B : Type
  [group : AddCommGroup B]
  [module : Module C.order B]
  U : H →* AddMonoid.End B
  commute : ∀ g x, U g (C.rootInOrder • x) = C.rootInOrder • U g x
  orbit : ∀ x, LC₁ O (fun g => U g x)
  compact : Wild.Compact O
  divisible : ∀ x : B, ∃ y, p • y = x
  i : E →ₗ[C.order] B
  inj : Function.Injective i
  equiv : ∀ g x, i (geom (j g) x) = U g (i x)
  first : ∀ b, C.uniformInOrder • b = 0 → ∃ x, i x = b
  lattice : PointLattice (rational U) p (p^a*d)

attribute [instance] Chart.group Chart.module

namespace Chart
variable {C} [IsDomain J]
  (X : Chart C p a geom j O d)
  (D : Points C p a geom N) (e : (Two → J) ≃ₗ[J] D.T)
  (b : Γ →* Matrix Two Two J)
  (act : ∀ g x, e (b g *ᵥ x) = D.action g (e x))

def place : (D.frameAt e b act).Place j X.U O where
  i := X.i.toAddMonoidHom
  inj := X.inj
  equiv := X.equiv
  φ := D.O.isogeny X.B
  surj := by
    have eq : C.uniformInOrder * weight p (p^a) C.rootInOrder = (p : C.order) := by
      rw [Cyclo.Data.uniformInOrder,weight_left,relation C D.prime D.order D.primitive,sub_zero]
    intro x
    obtain ⟨y,rfl⟩ := X.divisible x
    exact ⟨weight p (p^a) C.rootInOrder • y, show
      C.uniformInOrder • weight p (p^a) C.rootInOrder • y = p • y by
        rw [← mul_smul,eq,Nat.cast_smul_eq_nsmul]⟩
  commute g y := (C.commute_order _ (X.commute g) C.uniformInOrder y).symm
  orbit := X.orbit
  scalar x := (map_smul X.i C.uniformInOrder x).symm
  first := X.first


include D in
theorem totient : n.totient = (p-1) * p^a := by
  have h := D.order
  rw [h,Nat.totient_prime_pow_succ ((Nat.irreducible_iff_nat_prime p).mp D.prime),mul_comm]

include D in
theorem pos : 0 < n.totient := by
  have hp := ((Nat.irreducible_iff_nat_prime p).mp D.prime).one_lt
  rw [totient D]
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

local notation "W" => Tower.Place.localTower (X.place D e b act)
local notation "ram" => order_ramified C D.prime D.order D.primitive (W) (fun _ => rfl)

def points : LocalPoints (D.frameAt e b act) j O where
  B := X.B
  U := X.U
  v := X.place D e b act
  torsion := fixedFinite (W) (pos D) (ram) X.lattice
  finite y := by
    obtain ⟨s,hs⟩ := X.compact (fun g => {h | X.U h y = X.U g y}) (X.orbit y)
    exact ((s.finite_toSet).image (fun g => X.U g y)).subset (by
      rintro _ ⟨h,rfl⟩
      obtain ⟨g,hg,eq⟩ := hs h
      exact ⟨g,hg,Eq.symm eq⟩)

theorem finite : Finite ((X.points D e b act).v.localTower.quotient 1) :=
  finiteFirst (W) (pos D) (ram) X.lattice (totient D) (((Nat.irreducible_iff_nat_prime p).mp D.prime).one_lt)

end Chart
end ECPoints.Global.PowerLocal

#print axioms ECPoints.Global.PowerLocal.Chart.place
#print axioms ECPoints.Global.PowerLocal.Chart.points
#print axioms ECPoints.Global.PowerLocal.Chart.finite
