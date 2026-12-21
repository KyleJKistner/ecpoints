import Selmer.GeoGenerators

/-!
# The inverse limit of rational points

The integral geometric condition is additively isomorphic to the inverse
limit of rational point groups modulo successive powers of the isogeny.
The construction goes through actual continuous cocycles. Compatibility
of rational classes supplies fixed corrections to consecutive divisions.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} {J : G →* Module.End R D}
  (W : Tower π L N M)

def transition (m : ℕ) : W.quotient (m+1) →+ W.quotient m :=
  QuotientAddGroup.lift _ (W.project m) (by
    rintro _ ⟨y,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨W.isogeny 1 y,Subtype.ext ?_⟩
    change (W.φ ^ m) ((W.φ ^ 1) y.val) = (W.φ ^ (m+1)) y.val
    rw [pow_one,pow_succ]
    rfl)

theorem transition_project (m : ℕ) (x : rational M) :
    W.transition m (W.project (m+1) x) = W.project m x := rfl

def limit : AddSubgroup (∀ m, W.quotient m) where
  carrier := {x | ∀ m, W.transition m (x (m+1)) = x m}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun ha hb m => by rw [Pi.add_apply,Pi.add_apply,map_add,ha m,hb m]
  neg_mem' := fun ha m => by rw [Pi.neg_apply,Pi.neg_apply,map_neg,ha m]

theorem coordinates (x : W.limit) : ∃ a : ℕ → A,
    (∀ m, (W.φ ^ m) (a m) ∈ rational M) ∧
    (∀ m, W.φ (a (m+1)) - a m ∈ rational M) ∧
    (∀ m, ∃ b : rational M, (W.φ ^ m) (a m) = b.val ∧ W.project m b = x.val m) := by
  choose b hb using fun m => QuotientAddGroup.mk'_surjective (W.isogeny m).range (x.val m)
  have step (m : ℕ) : ∃ v, W.isogeny m v = b (m+1) - b m := by
    change b (m+1) - b m ∈ (W.isogeny m).range
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change W.project m (b (m+1) - b m) = 0
    rw [map_sub,← W.transition_project,show W.project (m+1) (b (m+1)) = _ from hb (m+1),
      x.property m,show W.project m (b m) = _ from hb m,sub_self]
  choose v hv using step
  choose div hdiv using W.surj
  let a : ℕ → A := Nat.rec (b 0).val (fun m y => div (y + (v m).val))
  have ha (m : ℕ) : W.φ (a (m+1)) = a m + (v m).val := hdiv _
  have he (m : ℕ) : (W.φ ^ m) (a m) = (b m).val := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih =>
      have e : (W.φ ^ m) (v m).val = (b (m+1)).val - (b m).val :=
        congrArg Subtype.val (hv m)
      rw [pow_succ]
      change (W.φ ^ m) (W.φ (a (m+1))) = _
      rw [ha,map_add,ih,e,add_sub_cancel]
  refine ⟨a,fun m => by rw [he]; exact (b m).property,fun m => ?_,
    fun m => ⟨b m,he m,hb m⟩⟩
  rw [ha,add_sub_cancel_left]
  exact (v m).property

namespace Points
variable {W} {E : Embedding J M} (P : W.Points E)

theorem transition_pointClass (m : ℕ) (c : P.subgroup) :
    W.transition m (P.pointClass (m+1) c) = P.pointClass m c := by
  obtain ⟨a,h⟩ := P.links_exists (m+1) c
  rw [P.pointClass_apply _ _ _ h,W.transition_project]
  obtain ⟨z,hz,y,hy,ha⟩ := h
  refine (P.pointClass_apply _ _ _ ⟨z,hz,W.φ y,?_,?_⟩).symm
  · funext g
    have e := congrArg W.φ (congrFun hy g)
    simp only [delta,Function.comp_apply,map_sub,W.commute,W.step] at e
    exact e
  · rw [pow_succ] at ha
    exact ha

def toLimit : P.subgroup →+ W.limit where
  toFun c := ⟨fun m => P.pointClass m c,fun m => P.transition_pointClass m c⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem toLimit_injective : Function.Injective P.toLimit := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  exact P.separated c fun m => (P.pointClass_kernel m c).mp
    (congrFun (congrArg Subtype.val hc) m)

theorem toLimit_surjective : Function.Surjective P.toLimit := by
  intro x
  obtain ⟨a,ha,hs,rep⟩ := W.coordinates x
  have step (g : G) (m : ℕ) : W.φ (delta M (a (m+1)) g) = delta M (a m) g := by
    have e := hs m g
    rw [map_sub] at e
    rw [delta,delta,map_sub,W.commute]
    exact sub_eq_sub_iff_sub_eq_sub.mp e
  have torsion (g : G) (m : ℕ) : (W.φ ^ m) (delta M (a m) g) = 0 := by
    rw [delta,map_sub,W.commute_pow,ha m g,sub_self]
  choose z hz using fun g => W.complete (fun m => delta M (a m) g) (torsion g) (step g)
  let u : Z π L N := ⟨z,W.adic_of_coordinates z a hz,W.closed_of_coordinates z a hz⟩
  have hu : (B π L N).mkQ u ∈ P.subgroup := (W.mem_integral P.digits P.compat u).mpr
    (fun m => ⟨a m,funext fun g => (hz g m).symm⟩)
  let c : P.subgroup := ⟨_,hu⟩
  refine ⟨c,Subtype.ext (funext fun m => ?_)⟩
  obtain ⟨b,hb,e⟩ := rep m
  exact (P.pointClass_apply m c b ⟨u,rfl,a m,funext fun g => (hz g m).symm,hb⟩).trans e

def limitEquiv : P.subgroup ≃+ W.limit :=
  AddEquiv.ofBijective P.toLimit ⟨P.toLimit_injective,P.toLimit_surjective⟩

end Points
end Selmer.KummerPreimage.Tower

#print axioms Selmer.KummerPreimage.Tower.coordinates
#print axioms Selmer.KummerPreimage.Tower.Points.toLimit_injective
#print axioms Selmer.KummerPreimage.Tower.Points.toLimit_surjective
#print axioms Selmer.KummerPreimage.Tower.Points.limitEquiv
