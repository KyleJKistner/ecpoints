import Selmer.TowerSequence
/-!
# Restricting the global division tower

Only the first geometric kernel has to be unchanged under the embedding
of global into local points. Division on global points then controls the
higher kernels and compatible sequences defining the Tate module.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower
open Primitive KummerControl
variable {G A R T : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G}
  {W : Tower π L N M} (c : W.Compatible)

variable {D B : Type*} [Group D] [AddCommGroup B] {j : D →* G}
  {U : D →* AddMonoid.End B} {O : D → Filter D}

structure Place (W : Tower π L N M) (j : D →* G) (U : D →* AddMonoid.End B)
    (O : D → Filter D) where
  i : A →+ B
  inj : Function.Injective i
  equiv : ∀ g a, i (M (j g) a) = U g (i a)
  φ : AddMonoid.End B
  surj : Function.Surjective φ
  commute : ∀ g b, φ (U g b) = U g (φ b)
  orbit : ∀ b, LC₁ O (fun g => U g b)
  scalar : ∀ a, φ (i a) = i (W.φ a)
  first : ∀ b, φ b = 0 → ∃ a, i a = b

namespace Place
variable (v : Place W j U O)

theorem powers (a : A) (n : ℕ) : (v.φ ^ n) (v.i a) = v.i ((W.φ ^ n) a) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (congrArg v.φ ih).trans (v.scalar _)

theorem all_kernels (n : ℕ) (b : B) (h : (v.φ ^ n) b = 0) : ∃ a, v.i a = b := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at h
    exact ⟨0,(map_zero v.i).trans h.symm⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha⟩ := ih (v.φ b) h
    obtain ⟨x,hx⟩ := W.surj a
    obtain ⟨y,hy⟩ := v.first (b - v.i x) (by rw [map_sub,v.scalar,hx,ha,sub_self])
    exact ⟨y + x,by rw [map_add,hy,sub_add_cancel]⟩

def localTower : Tower π (L.comp j) O U where
  φ := v.φ
  surj := v.surj
  commute := v.commute
  orbit := v.orbit
  t n := v.i.comp (W.t n)
  act n g x := (congrArg v.i (W.act n (j g) x)).trans (v.equiv g _)
  step n x := (v.scalar _).trans (congrArg v.i (W.step n x))
  kernel n x := by rw [AddMonoidHom.comp_apply,map_eq_zero_iff _ v.inj,W.kernel]
  separate x h := W.separate x (fun n => v.inj ((h n).trans (map_zero v.i).symm))
  complete b hb step := by
    choose a ha using fun n => v.all_kernels n (b n) (hb n)
    have kill (n : ℕ) : (W.φ ^ n) (a n) = 0 := by
      apply v.inj
      rw [← v.powers,ha,hb,map_zero]
    have down (n : ℕ) : W.φ (a (n+1)) = a n := by
      apply v.inj
      rw [← v.scalar,ha,ha,step]
    obtain ⟨x,hx⟩ := W.complete a kill down
    exact ⟨x,fun n => (congrArg v.i (hx n)).trans (ha n)⟩

include c in
theorem compatible : v.localTower.Compatible :=
  fun n x => (congrArg v.i (c n x)).trans (v.scalar _).symm

def embedding : Embedding ((primaryAction c).comp j) U where
  i := v.i.comp (primaryEmbedding c).i
  injective := v.inj.comp (primaryEmbedding c).injective
  act g _ := v.equiv g _

def points (digits : Digits π) (finite : ∀ b, (Set.range fun g => U g b).Finite)
    (torsion : v.localTower.FixedFinite) : v.localTower.Points (v.embedding c) :=
  ⟨digits,v.compatible c,fun a => (congrArg v.i (scalar_phi c a)).trans (v.scalar _).symm,
    primary c,finite,torsion⟩

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {m : ℕ}
  {L' : G →* Module.End S V} (Q : Level π m L L')

def localLevel (j : D →* G) : Level π m (L.comp j) (L'.comp j) where
  ρ := Q.ρ
  surj := Q.surj
  p := Q.p
  onto := Q.onto
  kernel := Q.kernel
  smul := Q.smul
  act g := Q.act (j g)

theorem identify (x : T) : v.localTower.t m x =
    (v.embedding c).i (((torsionSequence c Q).restrict j).i ((localLevel Q j).p x)) :=
  congrArg (v.i.comp (primaryEmbedding c).i) (torsionMap_eq c Q x).symm

end Place
end Selmer.KummerPreimage.Tower

#print axioms Selmer.KummerPreimage.Tower.Place.localTower
#print axioms Selmer.KummerPreimage.Tower.Place.identify
