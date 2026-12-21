import Bridge.EulerAll

/-!
# The actual image of the residual Kummer map

Work with the archive's predicate of principality in the geometric
point group, at the first residual level. The source is the rational
point group modulo p and has no finite generation hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

namespace ECPoints.Local.Points
open Function Module
open Selmer Primitive Bar ContinuousFibre ResidualRows FibreSubgroup KummerPreimage
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {A U V : Type} [AddCommGroup A] [AddCommGroup U] [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) G V} {M : G →* AddMonoid.End A}
local notation "k" => ZMod p

structure Datum (μ : Representation k G V) (M : G →* AddMonoid.End A)
    (j : U →+ A) extends KummerPreimage.Embedding μ M where
  orbit : ∀ x, IsLocallyConstant (fun g => M g x)
  divide : ∀ x, ∃ y : A, p • y = x
  kill : ∀ v, p • i v = 0
  fill : ∀ x, p • x = 0 → ∃ v, i v = x
  inj : Injective j
  fixed : ∀ x : A, x ∈ j.range ↔ ∀ g, M g x = x

variable {j : U →+ A} (D : Datum μ M j)
local notation "C" => cycles μ (𝓝)
local notation "H" => H1 μ (𝓝)
local notation "π" => Submodule.mkQ (boundaries μ (𝓝))

def Represents (x : U) (c : H) : Prop :=
  ∃ y : A, p • y = j x ∧ ∃ z : C, π z = c ∧ ∀ g, M g y - y = D.i (z.val g)

theorem represents (x : U) : ∃ c : H, Represents D x c := by
  obtain ⟨y,hy⟩ := D.divide (j x)
  have hx := (D.fixed (j x)).mp ⟨x,rfl⟩
  choose z hz using fun g : G => D.fill (M g y - y) (by
    rw [smul_sub,← map_nsmul,hy,hx,sub_self])
  have lc : IsLocallyConstant z := by
    refine IsLocallyConstant.desc z D.i ?_ D.injective
    simp only [comp_def,hz]
    exact (D.orbit y).comp (· - y)
  have cyc : d1 μ z = 0 := by
    funext g h
    change μ g (z h) - z (g*h) + z g = 0
    apply D.injective
    rw [map_add,map_sub,D.act,hz,hz,hz,map_zero,map_sub,map_mul]
    change M g (M h y) - M g y - (M g (M h y) - y) + (M g y - y) = 0
    abel
  let c : C := ⟨z,(IsLocallyConstant.iff_eventually_eq _).mp lc,cyc⟩
  exact ⟨π c,y,hy,c,rfl,fun g => (hz g).symm⟩

theorem unique {x : U} {c d : H} (hc : Represents D x c) (hd : Represents D x d) : c = d := by
  obtain ⟨y,hy,z,rfl,hz⟩ := hc
  obtain ⟨w,hw,a,rfl,ha⟩ := hd
  obtain ⟨v,hv⟩ := D.fill (y-w) (by rw [smul_sub,hy,hw,sub_self])
  refine (class_eq z a).mpr ⟨v,funext fun g => D.injective ?_⟩
  change D.i (μ g v - v) = D.i (z.val g - a.val g)
  rw [map_sub,map_sub,D.act,hv,← hz,← ha,map_sub]
  abel

theorem plus {x y : U} {c d : H} (hc : Represents D x c) (hd : Represents D y d) :
    Represents D (x+y) (c+d) := by
  obtain ⟨a,ha,z,rfl,hz⟩ := hc
  obtain ⟨b,hb,w,rfl,hw⟩ := hd
  refine ⟨a+b,by rw [smul_add,ha,hb,map_add],z+w,map_add _ _ _,fun g => ?_⟩
  change M g (a+b) - (a+b) = D.i (z.val g + w.val g)
  rw [map_add,map_add,← hz,← hw]
  abel

def connecting : U →+ H :=
  AddMonoidHom.mk' (fun x => (represents D x).choose) (fun x y =>
    unique D (represents D _).choose_spec
      (plus D (represents D x).choose_spec (represents D y).choose_spec))

theorem spec (x : U) : Represents D x (connecting D x) := (represents D x).choose_spec

theorem zero (x : U) : connecting D x = 0 ↔ ∃ u : U, p • u = x := by
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,hg⟩ := spec D x
    obtain ⟨v,hv⟩ := (class_zero z).mp (hz.trans h)
    have hx : y - D.i v ∈ j.range := by
      refine (D.fixed _).mpr fun g => ?_
      have e : μ g v - v = z.val g := congrFun hv g
      have a := hg g
      rw [← e,map_sub,D.act] at a
      rw [map_sub]
      rw [sub_eq_iff_eq_add.mp a]
      abel
    obtain ⟨u,hu⟩ := hx
    refine ⟨u,D.inj ?_⟩
    rw [map_nsmul,hu,smul_sub,hy,D.kill,sub_zero]
  · rintro ⟨u,rfl⟩
    refine unique D (spec D _) ⟨j u,(map_nsmul j _ _).symm,0,map_zero _,fun g => ?_⟩
    change M g (j u) - j u = D.i 0
    rw [(D.fixed (j u)).mp ⟨u,rfl⟩ g,sub_self,map_zero]

theorem image : (connecting D).range = Wild.kummer D.toEmbedding (𝓝) := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,_,z,hz,e⟩ := spec D x
    rw [← hz,Wild.mem_kummer]
    exact ⟨y,funext e⟩
  · rintro ⟨z,rfl,y,h⟩
    have e (g : G) : M g y - y = D.i (z.val g) := congrFun h g
    have hx : p • y ∈ j.range := by
      refine (D.fixed _).mpr fun g => sub_eq_zero.mp ?_
      rw [map_nsmul,← smul_sub,e,D.kill]
    obtain ⟨x,hx⟩ := hx
    exact ⟨x,unique D (spec D x) ⟨y,hx.symm,z,rfl,e⟩⟩

theorem kernel : (connecting D).ker = (nsmulAddMonoidHom (α := U) p).range :=
  AddSubgroup.ext fun x => zero D x

def quotient :
    (U ⧸ (nsmulAddMonoidHom (α := U) p).range) ≃+ Wild.kummer D.toEmbedding (𝓝) :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel D).symm).trans
    ((QuotientAddGroup.quotientKerEquivRange (connecting D)).trans
      (AddEquiv.addSubgroupCongr (image D)))

def toFixed (x : AddSubgroup.torsionBy U (p : ℤ)) : μ.invariants := by
  have hx : p • j x.val = 0 := by
    rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp x.property,map_zero]
  let v := (D.fill (j x.val) hx).choose
  have h : D.i v = j x.val := (D.fill _ hx).choose_spec
  exact ⟨v,fun g => D.injective (by rw [D.act,h,(D.fixed _).mp ⟨_,rfl⟩ g])⟩

theorem toFixed_spec (x : AddSubgroup.torsionBy U (p : ℤ)) :
    D.i (toFixed D x).val = j x.val := (D.fill (j x.val) (by
      rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp x.property,map_zero])).choose_spec

def torsion : (AddSubgroup.torsionBy U (p : ℤ)) ≃ μ.invariants :=
  Equiv.ofBijective (toFixed D) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply D.inj
      rw [← toFixed_spec D,← toFixed_spec D,h]
    · intro v
      have a : D.i v.val ∈ j.range := by
        refine (D.fixed _).mpr fun g => ?_
        rw [← D.act,(μ.mem_invariants _).mp v.property g]
      obtain ⟨x,hx⟩ := a
      have hx' : x ∈ AddSubgroup.torsionBy U (p : ℤ) :=
        AddSubgroup.torsionBy.nsmul_iff.mpr (D.inj (by rw [map_nsmul,hx,D.kill,map_zero]))
      exact ⟨⟨x,hx'⟩,Subtype.ext (D.injective ((toFixed_spec D _).trans hx))⟩)

end ECPoints.Local.Points

#print axioms ECPoints.Local.Points.quotient
#print axioms ECPoints.Local.Points.torsion
