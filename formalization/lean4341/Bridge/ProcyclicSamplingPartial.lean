import Bridge.ProcyclicSamplingGood

/-!
# Free coordinates inside an entangled label vector

Let U be the tested subset of the full label set T. If every prime
in U is good and away from p, its joint vector is uniform even after
an arbitrary restriction on the linear action and the remaining labels.
The restriction may thus include the coordinate at p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer

section Shifts
variable {G A : Type*} [Group G] [Group A]
    (f : G →* A) (P : G → Prop)
    (hs : ∀ a, ∃ u : G, f u = a ∧ ∀ g, P (u*g) ↔ P g)

include hs in
theorem shifts_equiv :
    ∃ e : {g : G // P g} ≃ A × {g : G // P g ∧ f g = 1},
      ∀ g, (e g).1 = f g.val := by
  choose u hu ht using hs
  let Y := {g : G // P g ∧ f g = 1}
  let φ : {g : G // P g} → A × Y := fun g =>
    (f g.val,⟨(u (f g.val))⁻¹*g.val,
      (ht _ _).mp (by rw [mul_inv_cancel_left]; exact g.property),
      by rw [map_mul,map_inv,hu,inv_mul_cancel]⟩)
  let ψ : A × Y → {g : G // P g} :=
    fun y => ⟨u y.1*y.2.val,(ht _ _).mpr y.2.property.1⟩
  refine ⟨⟨φ,ψ,?_,?_⟩,fun _ => rfl⟩
  · intro x
    exact Subtype.ext (mul_inv_cancel_left _ _)
  · rintro ⟨a,⟨g,hg,e⟩⟩
    have h : f (u a*g) = a := by rw [map_mul,hu,e,mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (u (f (u a*g)))⁻¹*(u a*g) = g
    rw [h,inv_mul_cancel_left]

include hs in
theorem shifts_count (σ : Equiv.Perm A) (Q : A → Prop) :
    Nat.card {g : G // P g ∧ Q (σ (f g))} * Nat.card A =
      Nat.card {g : G // P g} * Nat.card {v : A // Q v} := by
  obtain ⟨e,he⟩ := shifts_equiv f P hs
  let Y := {g : G // P g ∧ f g = 1}
  let a := e.trans (Equiv.prodCongr σ (Equiv.refl Y))
  let b : {g : {g : G // P g} // Q (σ (f g.val))} ≃
      {x : A × Y // Q x.1} := a.subtypeEquiv (fun g => by
        change Q (σ (f g.val)) ↔ Q (σ (e g).1)
        rw [he])
  let c := (Equiv.subtypeSubtypeEquivSubtypeInter P (fun g => Q (σ (f g)))).symm.trans
    (b.trans Equiv.prodSubtypeFstEquivSubtypeProd)
  rw [Nat.card_congr c,Nat.card_prod,Nat.card_congr e,Nat.card_prod]
  ac_rfl

end Shifts


variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T U : Finset Nat.Primes) (hUT : U ⊆ T)
    (hg : ∀ q ∈ U, q ≠ p ∧ Ramification.Good E q)

local notation "J₀" => Joint E p n k hk T

def embed (hUT : U ⊆ T) : U ↪ T :=
  ⟨fun i => ⟨i.val,hUT i.property⟩, fun _ _ h => Subtype.ext (congrArg (fun t : T => t.val) h)⟩

abbrev readPart (hUT : U ⊆ T) : J₀ →* Reading p k U :=
  MonoidHom.pi fun i =>
    (coordinate (p.val ^ k)).toMonoidHom.comp
      { toFun := fun g => g.val.2 (embed T U hUT i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }

variable (P : Joint E p n k hk T → Prop)

def Outside : Prop :=
  ∀ g h : J₀, g.val.1 = h.val.1 →
    (∀ i : T, i.val ∉ U → g.val.2 i = h.val.2 i) → (P g ↔ P h)

include hg in
theorem move_part (v : Reading p k U) :
    ∃ u : J₀, readPart E p n k hk T U hUT u = v ∧ u.val.1 = 1 ∧
      ∀ i : T, i.val ∉ U → u.val.2 i = 1 := by
  let φ := embed T U hUT
  let w : Vector p k T := Function.extend φ (fun i => encode _ (v i)) (fun _ => 1)
  have outside (i : T) (he : ¬ ∃ j, φ j = i) : w i = 1 :=
    Function.extend_apply' _ _ _ he
  have work (i : T) (hw : w i ≠ 1) : i.val ≠ p ∧ Ramification.Good E i.val := by
    obtain ⟨j,rfl⟩ := not_not.mp (mt (outside i) hw)
    exact hg j.val j.property
  obtain ⟨g,hl,hw⟩ := good_movable E p n k hk T w work
  refine ⟨(pair E p n k T hk).rangeRestrict g,?_,MonoidHom.mem_ker.mp hl,?_⟩
  · funext i
    change coordinate _ (labels p n k hk T g (φ i)) = v i
    rw [hw,show w (φ i) = encode _ (v i) from φ.injective.extend_apply _ _ _]
    exact (MulEquiv.ofBijective _ (encode_bijective (p.val ^ k))).symm_apply_apply (v i)
  · intro i hi
    change labels p n k hk T g i = 1
    rw [hw]
    apply outside
    rintro ⟨j,rfl⟩
    exact hi j.property

include hg in
theorem partial_uniform (hP : Outside E p n k hk T U P)
    (σ : Equiv.Perm (Reading p k U)) (Q : Reading p k U → Prop) :
    Nat.card {g : J₀ // P g ∧ Q (σ (readPart E p n k hk T U hUT g))} * (p.val^k)^U.card =
      Nat.card {g : J₀ // P g} * Nat.card {v // Q v} := by
  rw [← reading_card p k U]
  apply shifts_count
  intro a
  obtain ⟨u,h₁,h₂,h₃⟩ := move_part E p n k hk T U hUT hg a
  refine ⟨u,h₁,fun g => hP _ _ ?_ ?_⟩
  · exact (congrArg (· * g.val.1) h₂).trans (one_mul _)
  · intro i hi
    exact (congrArg (· * g.val.2 i) (h₃ i hi)).trans (one_mul _)

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.shifts_equiv
#print axioms ECPoints.Curve.Sampling.shifts_count
#print axioms ECPoints.Curve.Sampling.move_part
#print axioms ECPoints.Curve.Sampling.partial_uniform
