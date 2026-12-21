import Bridge.KummerExact

/-!
# Kummer classes of points on an elliptic curve over a local field

Transport the geometric p-torsion through the fixed embedding of
algebraic closures and use all points over the local algebraic closure
as primitives. The fixed points are precisely the local rational points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive ContinuousFibre ResidualRows KummerPreimage
open Function Module
open scoped Topology ECPoints.Tate Matrix

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p
local notation "V" => Leaf p

abbrev localPoints := Pt (spread E ℚ_[q])
abbrev localGeom := Pt (spread E (QL q))
abbrev rationalMap := Pt.act (A := E) (algebraMap ℚ_[q] (QL q))

def localAction : GLoc q →* AddMonoid.End (localGeom E q) where
  toFun g := Pt.act (g : QL q →+* QL q)
  map_one' := AddMonoidHom.ext (fun P => Pt.act_id P)
  map_mul' g h := AddMonoidHom.ext (fun P =>
    (Pt.act_act (h : QL q →+* QL q) P (g : QL q →+* QL q)).symm)

omit [E.IsElliptic] in
theorem local_orbit (P : localGeom E q) : IsLocallyConstant (fun g => localAction E q g P) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [eventually_eval _ g P.x,eventually_eval _ g P.y] with h hx hy
  change Pt.act (h : QL q →+* QL q) P = Pt.act (g : QL q →+* QL q) P
  apply Pt.ext
  · simp
  · simp only [Pt.x_act]; exact hx
  · simp only [Pt.y_act]; exact hy

omit [E.IsElliptic] in
theorem rational_iff (P : localGeom E q) :
    P ∈ (rationalMap E q).range ↔ ∀ g, localAction E q g P = P := by
  constructor
  · rintro ⟨Q,rfl⟩ g
    change Pt.act (g : QL q →+* QL q) (Pt.act _ Q) = Pt.act _ Q
    rw [Pt.act_act]
    exact congrArg (fun r => Pt.act r Q) (RingHom.ext (fun x => g.commutes x))
  · intro h
    refine Pt.exists_act _ ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => ?_)
      ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => ?_)
    · exact (Pt.x_act (g : QL q →+* QL q) P).symm.trans (congrArg Pt.x (h g))
    · exact (Pt.y_act (g : QL q →+* QL q) P).symm.trans (congrArg Pt.y (h g))

def localEmbed : V →+ localGeom E q :=
  (Pt.act (A := E) (via q)).comp
    (((p.val : AddMonoid.End (Tate.Geom E)).ker.subtype).comp
      (Tate.data E p).first.toAddMonoidHom)

theorem embed_injective : Injective (localEmbed E p q) := by
  intro v w h
  apply (Tate.data E p).first.injective
  exact Subtype.ext (Pt.act_injective (A := E) (via q) h)

theorem embed_killed (v : V) : p.val • localEmbed E p q v = 0 := by
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul k,ZMod.natCast_self,zero_smul,map_zero]

theorem embed_full (P : localGeom E q) (hP : p.val • P = 0) :
    ∃ v, localEmbed E p q v = P := by
  have h : Nat.card V = p.val ^ 2 := by
    change Nat.card (Fin 2 → k) = _
    simp
  exact (Reef.geometry.fibrous (spread E (QL q))).fill p.property.ne_zero _
    h (embed_injective E p q) (embed_killed E p q) hP

theorem embed_action (g : GLoc q) (v : V) :
    localEmbed E p q (localRep E p q g v) = localAction E q g (localEmbed E p q v) := by
  let P := ((Tate.data E p).first v).val
  change Pt.act (via q) ((Tate.data E p).first
    ((Tate.rep E p).bar.rho (loc q g) *ᵥ v)).val =
      Pt.act (g : QL q →+* QL q) (Pt.act (via q) P)
  rw [← Tate.residual_action]
  change Pt.act (via q) (Pt.act (loc q g : QB →+* QB) P) = _
  rw [Pt.act_act,Pt.act_act]
  exact congrArg (fun r => Pt.act r P) (RingHom.ext (via_loc q g))

def localData : Local.Points.Datum (localRep E p q) (localAction E q) (rationalMap E q) where
  i := localEmbed E p q
  injective := embed_injective E p q
  act := embed_action E p q
  orbit := local_orbit E q
  divide := (Reef.geometry.fibrous (spread E (QL q))).divide p.property.ne_zero
  kill := embed_killed E p q
  fill := embed_full E p q
  inj := Pt.act_injective _
  fixed := rational_iff E q

abbrev localQuot := localPoints E q ⧸ (nsmulAddMonoidHom (α := localPoints E q) p.val).range

abbrev localKummer := Wild.kummer (localData E p q).toEmbedding (𝓝)

def kummerImage : localQuot E p q ≃+ localKummer E p q :=
  Local.Points.quotient (localData E p q)

def localFixed :
    AddSubgroup.torsionBy (localPoints E q) (p.val : ℤ) ≃
      Representation.invariants (localRep E p q) :=
  Local.Points.torsion (localData E p q)

end ECPoints.Curve
#print axioms ECPoints.Curve.localData
#print axioms ECPoints.Curve.kummerImage
#print axioms ECPoints.Curve.localFixed
