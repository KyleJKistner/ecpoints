import Selmer.GeoModel

/-!
# Integral classes and separation

Approximate primitives at level n+e agree in degree n because the rational
primary torsion is killed by the e-th power of the isogeny.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} {J : G →* Module.End R D}

def rational (M : G →* AddMonoid.End A) : AddSubgroup A where
  carrier := {a | ∀ g, M g a = a}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun ha hb g => by rw [map_add,ha g,hb g]
  neg_mem' := fun ha g => by rw [map_neg,ha g]

namespace Tower
variable (W : Tower π L N M)

theorem commute_pow (m : ℕ) (g : G) (a : A) :
    (W.φ ^ m) (M g a) = M g ((W.φ ^ m) a) := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ']
    change W.φ ((W.φ ^ m) (M g a)) = M g (W.φ ((W.φ ^ m) a))
    rw [ih,W.commute]

def isogeny (m : ℕ) : rational M →+ rational M where
  toFun a := ⟨(W.φ ^ m) a.val,fun g => by rw [← W.commute_pow,a.property g]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

abbrev quotient (m : ℕ) := rational M ⧸ (W.isogeny m).range
abbrev project (m : ℕ) := QuotientAddGroup.mk' (W.isogeny m).range

theorem step_pow (n m : ℕ) (x : T) : (W.φ ^ m) (W.t (n+m) x) = W.t n x :=
  W.down (fun i => W.t (n+i) x) (fun i => W.step (n+i) x) m

theorem project_delta (m : ℕ) (x : T) : W.t m ∘ d0 L x = delta M (W.t m x) :=
  funext fun _ => by simp only [Function.comp_apply,d0,delta,map_sub,W.act]

theorem class_power (K : Lattice π L N) (m : ℕ) (z : Z π L N) :
    (∃ c, (B π L N).mkQ z = π ^ m • c) ↔
    ∃ x, delta M (W.t m x) = W.t m ∘ z.val := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨v,rfl⟩ := (B π L N).mkQ_surjective c
    rw [← map_smul] at hc
    obtain ⟨x,hx⟩ := (Submodule.Quotient.eq (B π L N)).mp hc
    change d0 L x = z.val - π ^ m • v.val at hx
    refine ⟨x,?_⟩
    rw [← W.project_delta,hx]
    funext g
    rw [Function.comp_apply,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,map_sub,
      (W.kernel _ _).mpr ⟨_,rfl⟩,sub_zero]
  · rintro ⟨x,hx⟩
    rw [← W.project_delta] at hx
    obtain ⟨c,hc⟩ := K.divide m (z - K.delta x) (fun g => (W.kernel _ _).mp (by
      change W.t m (z.val g - d0 L x g) = 0
      rw [map_sub,sub_eq_zero]
      exact (congrFun hx g).symm))
    exact ⟨(B π L N).mkQ c,by rw [← map_smul,← hc,map_sub,K.principal_zero,sub_zero]⟩

theorem separated (K : Lattice π L N) (bound : W.FixedBound) (c : H π L N)
    (h : ∀ n : ℕ, ∃ v, c = π ^ n • v) : c = 0 := by
  obtain ⟨z,rfl⟩ := (B π L N).mkQ_surjective c
  choose x hx using fun n => (W.class_power K n z).mp (h n)
  obtain ⟨e,he⟩ := bound
  have agree (n : ℕ) (y : T) (hy : delta M (W.t (n+e) y) = W.t (n+e) ∘ z.val) :
      W.t n y = W.t n (x (n+e)) := by
    have hf : W.t (n+e) (y - x (n+e)) ∈ rational M := by
      intro g
      have hg := congrFun (hy.trans (hx (n+e)).symm) g
      simp only [delta] at hg
      rw [map_sub,map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hg
    have hz := he _ hf ⟨_,W.killed _ _⟩
    rw [W.step_pow,map_sub,sub_eq_zero] at hz
    exact hz
  let b := fun n => W.t n (x (n+e))
  have step (n) : W.φ (b (n+1)) = b n := by
    unfold b
    rw [W.step]
    apply agree
    rw [show n+1+e = (n+e)+1 by omega]
    funext g
    have hu := congrArg W.φ (congrFun (hx (n+e+1)) g)
    simp only [delta,Function.comp_apply,map_sub,W.commute,W.step] at hu
    exact hu
  obtain ⟨y,hy⟩ := W.complete b (fun _ => W.killed _ _) step
  apply (K.kernel z).mpr
  refine ⟨y,Subtype.ext (funext fun g => sub_eq_zero.mp (W.separate _ ?_))⟩
  intro n
  rw [map_sub]
  change W.t n (d0 L y g) - W.t n (z.val g) = 0
  rw [sub_eq_zero]
  have hg := congrFun (hx (n+e)) g
  have hu := congrArg (W.φ ^ e) hg
  simp only [delta,Function.comp_apply,map_sub,W.commute_pow,W.step_pow] at hu
  rw [d0,map_sub,W.act,hy]
  exact hu

namespace Points
variable {W} {E : Embedding J M} (P : W.Points E)

theorem separated (c : P.subgroup) (h : ∀ n : ℕ, ∃ v, c = π ^ n • v) : c = 0 := by
  apply Subtype.ext
  apply W.separated P.lattice (FixedFinite.bound W P.torsion)
  intro n
  obtain ⟨v,hv⟩ := h n
  exact ⟨v.val,congrArg Subtype.val hv⟩

end Points
end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Tower.class_power
#print axioms Selmer.KummerPreimage.Tower.separated
#print axioms Selmer.KummerPreimage.Tower.Points.separated
