import MRField.Release.Selmer.RawFibre
import MRField.Release.Selmer.JetCoeff
import MRField.Release.Selmer.EquationSix

/-!
# Constant lifts and the actual cochain realization of (A.1) and (A.3)

The groups Λ, H.D v can be absolute groups. Γ and A.D v are recording
groups. The larger cochain modules are never identified with cohomology
of the recording groups. A trace on the deformed scalar fibre is used
first, and its actual reduction is used on cochains, including noncycles.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.CochainLift
open Boundary Frobenius DualNumber EquationSix TrivSqZeroExt
open scoped Selmer.Pairing

variable {Γ Λ S W R X Y U ι : Type*} [Group Γ] [Group Λ] [AddCommGroup W]
  [CommRing R] [StarRing R] [Module R W]
  {A : Sites Γ S} {H : Sites Λ S} {f : Translation.Form R W}

structure Square (H : Sites Λ S) (A : Sites Γ S) where
  π : Λ →* Γ
  r : ∀ v, H.D v →* A.D v
  loc : ∀ v g, π (H.loc v g) = A.loc v (r v g)

namespace Square
variable (P : Square H A)

def rawOne (x : Γ → W) (p : ∀ v, A.D v → W) (u : S → W) :
    RawFibre.One H (Jet.V R W) :=
  (fun g => Jet.incl R (x (P.π g)), fun v g => Jet.incl R (p v (P.r v g)),
    fun v => Jet.incl R (u v))

def rawTwo (z : Two A W) : RawFibre.Two H (Jet.V R W) :=
  (fun g h => Jet.incl R (z.1 (P.π g) (P.π h)), 0,
   fun v g => Jet.incl R (z.2 v (P.r v g)))


def top (t : A.Top R) : H.Top R[ε] :=
  (fun g h l => inl (t.1 (P.π g) (P.π h) (P.π l)),
   fun v g h => inl (t.2 v (P.r v g) (P.r v h)))

omit [StarRing R] in
theorem top_add (z t : A.Top R) : P.top (z+t) = P.top z + P.top t := by
  apply Prod.ext <;> funext i j k <;> simp [top]

omit [StarRing R] in
theorem top_smul (s : R) (z : A.Top R) :
    P.top (s • z) = (inl s : R[ε]) • P.top z := by
  apply Prod.ext <;> funext i j k <;> simp [top, smul_eq_mul]

def reduced (T : H.Top R[ε] →ₗ[R[ε]] R[ε]) : A.Top R →ₗ[R] R where
  toFun z := (T (P.top z)).fst
  map_add' z t := by rw [P.top_add, map_add]; rfl
  map_smul' s z := by rw [P.top_smul, map_smul]; rfl


omit [StarRing R] in
theorem fst_eq {z t : H.Top R[ε]} (T : H.Top R[ε] →ₗ[R[ε]] R[ε])
    (h : ∀ g i j, (z.1 g i j).fst = (t.1 g i j).fst)
    (l : ∀ v g i, (z.2 v g i).fst = (t.2 v g i).fst) :
    (T z).fst = (T t).fst := by
  have he : (ε : R[ε]) • z = (ε : R[ε]) • t := by
    apply Prod.ext <;> funext i j k <;> apply TrivSqZeroExt.ext <;>
      simp [smul_eq_mul, DualNumber.snd_mul, h, l]
  have e := congrArg (fun x => (T x).snd) he
  simpa [smul_eq_mul, DualNumber.snd_mul] using e

variable (c : Cochain f Γ ι) (d : Direction Γ R)

theorem pair_constant (T : H.Top R[ε] →ₗ[R[ε]] R[ε])
    (z : Two A W) (x : Γ → W) (p : ∀ v, A.D v → W) (u : S → W) :
    (T (RawFibre.left H (Jet.form f) ((Jet.L c d).comp P.π)
        (P.rawTwo z) (P.rawOne x p u))).fst =
      P.reduced T (product A c z x) := by
  apply fst_eq
  · intro g h l
    simp [RawFibre.left, Bar.cup21, rawOne, rawTwo, top, product]
  · intro v g h
    simp [RawFibre.left, Bar.cup11, Bar.cup20, rawOne, rawTwo, top, product, P.loc]


/-- Either the direction is fixed at the place or the positive image
vanishes there. This concerns just the chosen positive elements. -/
def Unchanged (A : Sites Γ S) (d : Direction Γ R) (p : ∀ v, A.D v → W) :=
  ∀ v, (∀ g, d.ψ (A.loc v g) = 0) ∨ (∀ g, p v g = 0)

theorem positive_closed (p : ∀ v, A.D v → W) (fix : Unchanged A d p)
    (cycle : ∀ v, Bar.d1 (c.L.comp (A.loc v)) (p v) = 0) (v : S) :
    Bar.d1 (((Jet.L c d).comp P.π).comp (H.loc v))
      (fun g => Jet.incl R (p v (P.r v g))) = 0 := by
  funext g h
  apply Jet.ext
  · have he := congrFun (congrFun (cycle v) (P.r v g)) (P.r v h)
    simpa [Bar.d1, P.loc] using he
  · rcases fix v with e | e <;> simp [Bar.d1, P.loc, e]

theorem difference (x : Γ → W) (p : ∀ v, A.D v → W) (u : S → W)
    (fix : Unchanged A d p) (cycle : ∀ v, Bar.d1 (c.L.comp (A.loc v)) (p v) = 0) :
    let z := delta A c d x p u
    RawFibre.diff H ((Jet.L c d).comp P.π) (P.rawOne x p u) =
      P.rawTwo (coord Prod.fst z) + (ε : R[ε]) • P.rawTwo (coord Prod.snd z) := by
  intro z
  apply Prod.ext
  · funext g h
    apply Jet.ext <;> simp [z, delta, coord, twist, RawFibre.diff, rawOne, rawTwo, Bar.d1]
  · apply Prod.ext
    · funext v
      simpa [RawFibre.diff, rawOne, rawTwo] using P.positive_closed c d p fix cycle v
    · funext v g
      apply Jet.ext <;> simp [z, delta, coord, minusDh, twist, RawFibre.diff, rawOne,
        rawTwo, Bar.d0, P.loc]; abel


/-- The positive component is forced by the local primitive. -/
def pos (A : Sites Γ S) (u : S → ι → W) (i : ι) (v : S) (g : A.D v) :=
  c.x (A.loc v g) i - (c.L (A.loc v g) (u v i) - u v i)

theorem pos_closed (u : S → ι → W) (i : ι) (v : S) :
    Bar.d1 (c.L.comp (A.loc v)) (pos c A u i v) = 0 := by
  funext g h
  simp only [pos, Bar.d1, MonoidHom.comp_apply, map_mul, c.x_mul, Module.End.mul_apply,
    map_sub, Pi.zero_apply]
  abel

variable [AddCommGroup X] [AddCommGroup Y] [Module R[ε] X] [Module R[ε] Y]
    {D : X →ₗ[R[ε]] Y}

abbrev Fibre (D : X →ₗ[R[ε]] Y) :=
  RawFibre.Data H (Jet.form f) ((Jet.L c d).comp P.π) ((Jet.chi c).comp P.π) D

variable {P c d} (F : P.Fibre c d D)

/-- Admissibility asserts membership in the actual cochain modules. -/
structure Admissible (F : P.Fibre c d D) (u : S → ι → W) : Prop where
  one : ∀ (x : Γ → W) i h, ∃ a, F.a a = P.rawOne x (pos c A u i) h
  two : ∀ z, ∃ b, F.b b = P.rawTwo z


namespace Admissible
variable {F} {u : S → ι → W} (J : Admissible F u)

def first (x : Γ → W) (i : ι) (h : S → W) : X := (J.one x i h).choose

def second : Two A W →+ Y := AddMonoidHom.mk' (fun z => (J.two z).choose) (by
  intro z t
  apply F.faithful
  rw [map_add, (J.two _).choose_spec, (J.two _).choose_spec, (J.two _).choose_spec]
  simp [rawTwo, Prod.mk_add_mk]
  exact ⟨rfl, rfl⟩)

theorem eval_first (x : Γ → W) (i : ι) (h : S → W) :
    F.a (J.first x i h) = P.rawOne x (pos c A u i) h := (J.one x i h).choose_spec

theorem eval_second (z : Two A W) : F.b (J.second z) = P.rawTwo z := (J.two z).choose_spec

def realize (fix : ∀ i, Unchanged A d (pos c A u i)) :
    Realization A c d F.cups (P.reduced F.tr) ι where
  inc := pos c A u
  one := J.first
  two := J.second
  differential x i h := by
    apply F.faithful
    rw [F.comm, J.eval_first, map_add, map_smul, J.eval_second, J.eval_second]
    exact P.difference c d x _ h (fix i) (pos_closed c u i)
  pairing z x i h := by
    change (F.tr (RawFibre.left _ _ _ (F.b (J.second z)) (F.a (J.first x i h)))).fst = _
    rw [J.eval_first, J.eval_second]
    exact P.pair_constant c d _ z x _ h


theorem cycles (fix : ∀ i, Unchanged A d (pos c A u i)) :
    (J.realize fix).Cycles id u := by
  intro i v g
  change c.x (A.loc v g) i - pos c A u i v g = _
  simp [pos]

end Admissible

theorem unchanged [DecidableEq S] {u : S → ι → W} {tr : A.Top R →ₗ[R] R}
    {k : R} (cond : A.conditions c d u tr k) (i : ι) :
    Unchanged A d (pos c A u i) := by
  intro v
  rcases cond v with p | q
  · exact Or.inl p.2.2
  · exact Or.inr fun g => sub_eq_zero.mpr (q.1.1 g i)

end Square
end Selmer.CochainLift

#print axioms Selmer.CochainLift.Square.Admissible.realize
#print axioms Selmer.CochainLift.Square.Admissible.cycles
#print axioms Selmer.CochainLift.Square.unchanged
