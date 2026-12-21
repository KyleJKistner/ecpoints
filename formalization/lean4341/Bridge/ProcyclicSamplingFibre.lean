import Bridge.ProcyclicSampling

/-!
# Exact finite counts under arbitrary retained side conditions

A finite recording quotient may include more coordinates than the ones
used for the test. For a cut depending on the linear action and an
abelian side quotient, shifts by suitable commutators act transitively
on the fibres of any surjective additive readout of the tuple.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable {F T : Type*} [Group F] [AddCommGroup T]

private theorem equal_card (cut : F → Prop) (read : F → T)
    (shift : ∀ d : T, ∃ a : F, ∀ g, (cut (a*g) ↔ cut g) ∧ (cut g → read (a*g) = d + read g))
    (v : T) :
    Nat.card {g : F // cut g} =
      Nat.card T * Nat.card {g : {g : F // cut g} // read g.val = v} := by
  let X := {g : F // cut g}
  let w := fun g : X => read g.val
  have h (t : T) : Nonempty ({g : X // w g = t} ≃ {g : X // w g = v}) := by
    obtain ⟨a,ha⟩ := shift (v-t)
    let e : X ≃ X := Equiv.subtypeEquiv (Equiv.mulLeft a) (fun g => (ha g).1.symm)
    refine ⟨Equiv.subtypeEquiv e (fun g => ?_)⟩
    change read g.val = t ↔ read (a*g.val) = v
    rw [(ha g.val).2 g.property]
    exact ⟨fun he => by rw [he,sub_add_cancel], fun he =>
      add_left_cancel (he.trans (sub_add_cancel v t).symm)⟩
  let e := (Equiv.sigmaFiberEquiv w).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun t => Classical.choice (h t)))
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)


variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p

variable [Fintype ι] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (z : ι → Cycle E p) (hz : LinearIndependent (ZMod p) (classes E p z))
    (ψ : χ.ker →* B) (φ : χ.ker →* F) (hφ : Function.Surjective φ)
    (cut : F → Prop)
    (hcut : ∀ u v : χ.ker, residual E p u.val = residual E p v.val → ψ u = ψ v →
      (cut (φ u) ↔ cut (φ v)))

include hp hi hz hφ hcut in
theorem readout_count (read : F → T) (proj : (ι → V) →+ T)
    (hproj : Function.Surjective proj)
    (hread : ∀ g : χ.ker, cut (φ g) → read (φ g) = proj (values E p z g.val))
    (v : T) :
    Nat.card {g : F // cut g} =
      Nat.card T * Nat.card {g : {g : F // cut g} // read g.val = v} := by
  apply equal_card
  intro d
  obtain ⟨y,rfl⟩ := hproj d
  obtain ⟨u,hu,he,hx⟩ := kernel_values E p χ hp hi ψ (classes E p z) hz y
  have ht : values E p z u.val = y := funext hx
  refine ⟨φ u,fun g => ?_⟩
  obtain ⟨g,rfl⟩ := hφ g
  rw [← map_mul]
  have hc := hcut (u*g) g (by rw [Subgroup.coe_mul,map_mul,hu,one_mul])
    (by rw [map_mul,he,one_mul])
  refine ⟨hc,fun hg => ?_⟩
  have hh : values E p z (u*g).val = y + values E p z g.val := by
    funext i
    rw [Subgroup.coe_mul,values_mul,hu,Module.End.one_apply,ht,Pi.add_apply]
  rw [hread _ (hc.mpr hg),hread _ hg,hh,map_add]


include hp hi hz hφ hcut in
theorem tuple_count (read : F → ι → V)
    (hread : ∀ g : χ.ker, cut (φ g) → read (φ g) = values E p z g.val)
    (v : ι → V) :
    Nat.card {g : F // cut g} =
      p.val ^ (2 * Fintype.card ι) *
        Nat.card {g : {g : F // cut g} // read g.val = v} := by
  rw [← tuple_card p (ι := ι)]
  exact readout_count E p χ hp hi z hz ψ φ hφ cut hcut read
    (AddMonoidHom.id _) Function.surjective_id hread v

abbrev Coinvariants (r : Module.End (ZMod p) (V)) :=
  (V) ⧸ LinearMap.range (r - 1)

def width (r : Module.End (ZMod p) (V)) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.ker (r - 1))

lemma coinvariant_card (r : Module.End (ZMod p) (V)) :
    Nat.card (Coinvariants p r) = p.val ^ width p r := by
  have h : Module.finrank (ZMod p) (Coinvariants p r) = width p r := by
    apply add_right_cancel (b := Module.finrank (ZMod p) (LinearMap.range (r - 1)))
    unfold Coinvariants width
    rw [Submodule.finrank_quotient_add_finrank,add_comm,LinearMap.finrank_range_add_finrank_ker]
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,h]

def readTuple (r : Module.End (ZMod p) (V)) :
    (ι → V) →+ (ι → Coinvariants p r) where
  toFun v i := (LinearMap.range (r - 1)).mkQ (v i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _


omit [Fintype ι] in
lemma readTuple_onto (r : Module.End (ZMod p) (V)) :
    Function.Surjective (readTuple (ι := ι) p r) := by
  intro y
  choose x hx using fun i => (LinearMap.range (r - 1)).mkQ_surjective (y i)
  exact ⟨x,funext hx⟩

include hp hi hz hφ hcut in
theorem coinvariant_count (r : Module.End (ZMod p) (V))
    (read : F → ι → Coinvariants p r)
    (hread : ∀ g : χ.ker, cut (φ g) → read (φ g) = readTuple p r (values E p z g.val))
    (v : ι → Coinvariants p r) :
    Nat.card {g : F // cut g} =
      p.val ^ (width p r * Fintype.card ι) *
        Nat.card {g : {g : F // cut g} // read g.val = v} := by
  have h := readout_count E p χ hp hi z hz ψ φ hφ cut hcut read (readTuple p r)
    (readTuple_onto p r) hread v
  rwa [Nat.card_fun,coinvariant_card,show Nat.card ι = Fintype.card ι from Nat.card_eq_fintype_card,← pow_mul] at h


include hp hi hz hφ hcut in
theorem two_classes (h2 : Fintype.card ι = 2) (r : Module.End (ZMod p) (V))
    (read : F → ι → Coinvariants p r)
    (hread : ∀ g : χ.ker, cut (φ g) → read (φ g) = readTuple p r (values E p z g.val)) :
    Nat.card {g : F // cut g} =
      p.val ^ (2 * width p r) *
        Nat.card {g : {g : F // cut g} // read g.val = 0} := by
  simpa only [h2,mul_comm (width p r) 2] using
    coinvariant_count E p χ hp hi z hz ψ φ hφ cut hcut r read hread 0


end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.readout_count
#print axioms ECPoints.Curve.Sampling.tuple_count
#print axioms ECPoints.Curve.Sampling.coinvariant_card
#print axioms ECPoints.Curve.Sampling.coinvariant_count
#print axioms ECPoints.Curve.Sampling.two_classes
