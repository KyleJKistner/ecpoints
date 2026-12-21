import Selmer.GeoControl

/-!
# Integral Kummer classes modulo powers of the uniformizer

At every level the geometric condition surjects onto the rational point
group modulo the isogeny power, with kernel π^m times the condition.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower.Points
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} {J : G →* Module.End R D}
  {W : Tower π L N M} {E : Embedding J M} (P : W.Points E)

/-- A division point y represents c at level m on the geometric side. -/
def Links (m : ℕ) (c : P.subgroup) (a : rational M) : Prop :=
  ∃ z : Z π L N, (B π L N).mkQ z = c.val ∧
    ∃ y, delta M y = W.t m ∘ z.val ∧ (W.φ ^ m) y = a.val

theorem links_exists (m : ℕ) (c : P.subgroup) : ∃ a, P.Links m c a := by
  obtain ⟨z,hz⟩ := (B π L N).mkQ_surjective c.val
  obtain ⟨y,hy⟩ := (W.mem_integral P.digits P.compat z).mp (hz.symm ▸ c.property) m
  have ha : (W.φ ^ m) y ∈ rational M := by
    intro g
    rw [← sub_eq_zero,← W.commute_pow,← map_sub]
    change (W.φ ^ m) (delta M y g) = 0
    rw [hy]
    exact W.killed _ _
  exact ⟨⟨_,ha⟩,z,hz,y,hy,rfl⟩

theorem links_onto (m : ℕ) (a : rational M) : ∃ c, P.Links m c a := by
  obtain ⟨b,hb,step⟩ := W.divisions 0 a.val
  have h := (W.down b step m).trans hb
  obtain ⟨z,hz,all⟩ := W.lift m (b m) (fun g => by
    rw [delta,map_sub,W.commute_pow,h,a.property g,sub_self])
  exact ⟨⟨_,(W.mem_integral P.digits P.compat z).mpr all⟩,z,rfl,b m,hz.symm,h⟩

variable {P} {m : ℕ} {c d : P.subgroup} {a b : rational M}

theorem Links.sub (h : P.Links m c a) (k : P.Links m d b) : P.Links m (c-d) (a-b) := by
  obtain ⟨z,hz,y,hy,ha⟩ := h
  obtain ⟨w,hw,x,hx,hb⟩ := k
  refine ⟨z-w,by rw [map_sub,hz,hw]; rfl,y-x,?_,by rw [map_sub,ha,hb]; rfl⟩
  funext g
  change M g (y-x) - (y-x) = W.t m (z.val g - w.val g)
  rw [map_sub,map_sub]
  have e : M g y - y = W.t m (z.val g) := congrFun hy g
  have f : M g x - x = W.t m (w.val g) := congrFun hx g
  rw [← e,← f]
  abel

theorem Links.kernel (h : P.Links m c a) :
    W.project m a = 0 ↔ ∃ v : P.subgroup, c = π ^ m • v := by
  obtain ⟨z,hz,y,hy,ha⟩ := h
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    have e : (W.φ ^ m) (y - b.val) = 0 := by
      rw [map_sub,ha,sub_eq_zero]
      exact (congrArg Subtype.val hb).symm
    obtain ⟨x,hx⟩ := W.onto_torsion m _ e
    obtain ⟨v,hv⟩ := (W.class_power P.lattice m z).mpr ⟨x,by
      rw [hx,← hy]
      funext g
      rw [delta,delta,map_sub,b.property g]
      abel⟩
    rw [hz] at hv
    have mem : v ∈ P.subgroup := by
      have sat := W.saturated P.digits P.compat
      have pow (n : ℕ) (w : H π L N) (hw : π ^ n • w ∈ P.subgroup) : w ∈ P.subgroup := by
        induction n with
        | zero => simpa using hw
        | succ n ih =>
          rw [pow_succ',mul_smul] at hw
          exact ih (sat _ hw)
      exact pow m v (hv ▸ c.property)
    exact ⟨⟨v,mem⟩,Subtype.ext hv⟩
  · rintro ⟨v,hv⟩
    obtain ⟨x,hx⟩ := (W.class_power P.lattice m z).mp
      ⟨v.val,hz.trans (congrArg Subtype.val hv)⟩
    have fixed : y - W.t m x ∈ rational M := by
      intro g
      have e := congrFun (hy.trans hx.symm) g
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp e
    exact ⟨⟨_,fixed⟩,Subtype.ext (show (W.φ ^ m) (y - W.t m x) = a.val by
      rw [map_sub,W.killed,sub_zero,ha])⟩

end Selmer.KummerPreimage.Tower.Points

#print axioms Selmer.KummerPreimage.Tower.Points.links_exists
#print axioms Selmer.KummerPreimage.Tower.Points.links_onto
#print axioms Selmer.KummerPreimage.Tower.Points.Links.kernel
