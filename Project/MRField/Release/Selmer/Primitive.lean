import MRField.Release.Selmer.Boundary
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.Tendsto
import Mathlib.GroupTheory.Congruence.Hom

/-!
# From fibre cycles to global cup primitives

The groups here are the original global and local groups, with neighbourhood
filters supplied as arguments. For discrete coefficients, `LC₁` and `LC₂`
express continuity by constancy on neighbourhoods and on rectangles.
The sole global arithmetic hypothesis, `InjectiveH₂`, concerns these
cochains. It is independent of the representation W and the chosen cycles.

In the application take Γ = G_{ℚ,S'} before adjoining the two new primes.
Only after choosing the continuous primitive may one pass to a common
finite quotient. The last section constructs this quotient from a finite
representation recording the old action, together with x and b. It also
allows pulling the data back to a larger group and including additional
finite characters in the representation. No injectivity on H² of any such
finite quotient is assumed or inferred.
-/

set_option autoImplicit false
namespace Selmer.Primitive
open Filter Frobenius

variable {Γ D S R W ι : Type*}

/-- Discrete-valued continuous one-cochains, using neighbourhood filters N. -/
def LC₁ (N : Γ → Filter Γ) (x : Γ → R) : Prop :=
  ∀ g, ∀ᶠ g' in N g, x g' = x g

/-- Discrete-valued continuous two-cochains. -/
def LC₂ (N : Γ → Filter Γ) (a : Γ → Γ → R) : Prop :=
  ∀ g h, ∃ U ∈ N g, ∃ V ∈ N h, ∀ g' ∈ U, ∀ h' ∈ V, a g' h' = a g h

/-- Local groups, their neighbourhood filters and continuous restriction maps.
These places need not include the two future marked primes of Boundary.Sites. -/
structure Places (S Γ : Type*) [Group Γ] (N : Γ → Filter Γ) where
  D : S → Type*
  grp : ∀ v, Group (D v)
  loc : ∀ v, D v →* Γ
  M : ∀ v, D v → Filter (D v)
  cont : ∀ v g, Tendsto (loc v) (M v g) (N (loc v g))

attribute [instance] Places.grp

variable [Group Γ] [CommRing R] {N : Γ → Filter Γ}

/-- Inhomogeneous differential, with the scalar action via χ. -/
def d₁ (χ : Γ →* R) (b : Γ → R) (g h : Γ) : R :=
  χ g * b h - b (g*h) + b g

/-- Trivial local-global kernel on continuous H², stated on representatives. -/
def InjectiveH₂ (A : Places S Γ N) (χ : Γ →* R) : Prop :=
  ∀ a : Γ → Γ → R, LC₂ N a → Boundary.d₂ χ a = 0 →
    (∀ v, ∃ z : A.D v → R, LC₁ (A.M v) z ∧
      d₁ (χ.comp (A.loc v)) z = fun g h => a (A.loc v g) (A.loc v h)) →
    ∃ b : Γ → R, LC₁ N b ∧ d₁ χ b = a

section Coordinates

variable {k κ : Type*} [CommRing k] [Module k R] [Fintype κ]

omit [Group Γ] [CommRing k] in
private theorem lc_tuple (b : κ → Γ → k) (hb : ∀ l, LC₁ N (b l)) :
    LC₁ N (fun g l => b l g) := by
  intro g
  have aux (s : Finset κ) : ∀ᶠ h in N g, ∀ l ∈ s, b l h = b l g := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert l s _ ih =>
      exact ((hb l g).and ih).mono fun h e => by simpa using e
  exact (aux Finset.univ).mono fun h e => funext fun l => e l (Finset.mem_univ _)

/-- Extend the local-global input from k(1) to a finite direct sum of
copies, e.g. R(1) in a basis over the prime field. No flat base change
for general group cohomology is needed. -/
theorem InjectiveH₂.extend {A : Places S Γ N} {χ₀ : Γ →* k} (inj : InjectiveH₂ A χ₀)
    (e : R ≃ₗ[k] (κ → k)) (χ : Γ →* R) (act : ∀ g r, χ g * r = χ₀ g • r) :
    InjectiveH₂ A χ := by
  intro a ha closed trivial
  let a' (l : κ) (g h : Γ) := e (a g h) l
  have step (l : κ) : ∃ b : Γ → k, LC₁ N b ∧ d₁ χ₀ b = a' l := by
    apply inj
    · intro g h
      obtain ⟨U,hU,V,hV,t⟩ := ha g h
      exact ⟨U,hU,V,hV,fun g' hg h' hh => congrArg (fun r => e r l) (t g' hg h' hh)⟩
    · funext g h m
      have t := congrArg (fun z => e (z g h m) l) closed
      simpa only [Boundary.d₂, act, map_add, map_sub, map_smul, map_zero,
        Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a'] using t
    · intro v
      obtain ⟨z,hz,dz⟩ := trivial v
      refine ⟨fun g => e (z g) l, fun g => (hz g).mono fun _ h =>
        congrArg (fun r => e r l) h, ?_⟩
      funext g h
      have t := congrArg (fun y => e (y g h) l) dz
      simpa only [d₁, MonoidHom.comp_apply, act, map_add, map_sub, map_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a'] using t
  choose b hb db using step
  refine ⟨fun g => e.symm (fun l => b l g),
    fun g => (lc_tuple b hb g).mono fun _ h => congrArg e.symm h, ?_⟩
  funext g h
  apply e.injective
  funext l
  simp only [d₁, act, map_add, map_sub, map_smul, e.apply_symm_apply,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  exact congrFun (congrFun (db l) g) h

end Coordinates

variable [StarRing R] [AddCommGroup W] [Module R W] {f : Translation.Form R W}

/-- The action and one-cocycles, before choosing any scalar primitives. -/
structure Cycles (f : Translation.Form R W) (ι : Type*) (N : Γ → Filter Γ) where
  L : Γ →* Module.End R W
  χ : Γ →* R
  χ_star : ∀ g, star (χ g) = χ g
  sim : ∀ g a b, f.pair (L g a) (L g b) = χ g * f.pair a b
  x : Γ → ι → W
  x_mul : ∀ g h i, x (g*h) i = x g i + L g (x h i)
  lc_L : LC₁ N L
  lc_χ : LC₁ N χ
  lc_x : ∀ i, LC₁ N (fun g => x g i)

namespace Cycles

variable (c : Cycles f ι N)

private theorem add_right (f : Translation.Form R W) (a b d : W) :
    f.pair a (b+d) = f.pair a b + f.pair a d := by
  rw [f.skew (b+d) a, f.add, star_add, neg_add, ← f.skew, ← f.skew]

def cup (i j : ι) (g h : Γ) := f.pair (c.x g i) (c.L g (c.x h j))

theorem lc_cup (i j : ι) : LC₂ N (c.cup i j) := by
  intro g h
  refine ⟨_, ((c.lc_x i g).and (c.lc_L g)), _, c.lc_x j h, ?_⟩
  intro g' hg h' hh
  change c.x g' i = c.x g i ∧ c.L g' = c.L g at hg
  change c.x h' j = c.x h j at hh
  rw [cup, hg.1, hg.2, hh, cup]

/-- The scalar action on the first term of d₂ is essential. -/
theorem cup_closed (i j : ι) : Boundary.d₂ c.χ (c.cup i j) = 0 := by
  funext g h k
  simp only [Boundary.d₂, cup, c.x_mul, map_mul, Module.End.mul_apply,
    map_add, f.add, add_right, c.sim, Pi.zero_apply]
  abel

variable [Group D] (loc : D →* Γ)

/-- A local fibre cycle is specified by the positive image p and the
zero-cochain u. Its positive image is automatically a one-cocycle. -/
structure Fibre (loc : D →* Γ) where
  p : D → ι → W
  u : ι → W
  rel : ∀ g i, c.x (loc g) i - p g i = c.L (loc g) (u i) - u i

namespace Fibre

variable {c loc} (F : c.Fibre loc)

theorem positive_mul (g h : D) (i : ι) :
    F.p (g*h) i = F.p g i + c.L (loc g) (F.p h i) := by
  have hp (a : D) : F.p a i = c.x (loc a) i - (c.L (loc a) (F.u i) - F.u i) :=
    (eq_sub_iff_add_eq'.mpr (sub_eq_iff_eq_add.mp (F.rel a i)).symm)
  rw [hp, hp g, hp h, map_mul, map_mul, c.x_mul, Module.End.mul_apply, map_sub, map_sub]
  abel

/-- To the primitive a of the positive cup add the local term in (A.3),
namely uᵢ ∪ res(xⱼ) − pᵢ ∪ uⱼ. -/
def correction (i j : ι) (a : D → R) (g : D) : R :=
  a g + f.pair (F.u i) (c.x (loc g) j) - f.pair (F.p g i) (c.L (loc g) (F.u j))

theorem lc_correction {M : D → Filter D}
    (cont : ∀ g, Tendsto loc (M g) (N (loc g))) (i j : ι) {a : D → R}
    (ha : LC₁ M a) : LC₁ M (F.correction i j a) := by
  intro g
  have t := (cont g).eventually (((c.lc_x i _).and (c.lc_x j _)).and (c.lc_L _))
  refine ((ha g).and t).mono fun h e => ?_
  dsimp only at e
  have hp : F.p h i = F.p g i := by
    have hh := F.rel h i
    rw [e.2.1.1, e.2.2, ← F.rel] at hh
    exact sub_right_injective hh
  rw [correction, correction, hp, e.1, e.2.1.2, e.2.2]

/-- Exactness of the restricted cup as an identity on ordinary cochains. -/
theorem d_correction (i j : ι) {a : D → R}
    (da : d₁ (c.χ.comp loc) a =
      fun g h => f.pair (F.p g i) (c.L (loc g) (F.p h j))) :
    d₁ (c.χ.comp loc) (F.correction i j a) =
      fun g h => c.cup i j (loc g) (loc h) := by
  funext g h
  have ha := congrFun (congrFun da g) h
  simp only [d₁, MonoidHom.comp_apply] at ha
  have left := congrArg (fun w => f.pair w (c.L (loc g) (c.x (loc h) j)))
    (sub_eq_sub_iff_add_eq_add.mp (F.rel g i))
  have right := congrArg (fun w => f.pair (F.p g i) (c.L (loc g) w))
    (sub_eq_sub_iff_add_eq_add.mp (F.rel h j))
  simp only [f.add] at left
  simp only [map_add, add_right] at right
  simp only [d₁, correction, cup, F.positive_mul, MonoidHom.comp_apply,
    map_mul, Module.End.mul_apply, c.x_mul, f.add, add_right, c.sim, mul_sub, mul_add]
  rw [eq_sub_iff_add_eq.mpr left, eq_sub_iff_add_eq.mpr right, c.sim, ← ha]
  abel

end Fibre

variable {A : Places S Γ N} (F : ∀ v, c.Fibre (A.loc v))

/-- Local arithmetic input, only on the positive images. -/
def PositiveExact : Prop :=
  ∀ v i j, ∃ a : A.D v → R, LC₁ (A.M v) a ∧
    d₁ (c.χ.comp (A.loc v)) a =
      fun g h => f.pair ((F v).p g i) (c.L (A.loc v g) ((F v).p h j))

/-- This includes the case of a strictly isotropic positive image, as
well as zero positive images at acyclic places. -/
theorem positive_of_isotropic
    (iso : ∀ v i j g h, f.pair ((F v).p g i) (c.L (A.loc v g) ((F v).p h j)) = 0) :
    c.PositiveExact F := by
  intro v i j
  refine ⟨0, fun _ => Eventually.of_forall fun _ => rfl, ?_⟩
  funext g h
  simp [d₁, iso]

/-- The full restricted cup is a continuous coboundary at every place. -/
theorem local_exact (hF : c.PositiveExact F) (i j : ι) (v : S) :
    ∃ z : A.D v → R, LC₁ (A.M v) z ∧
      d₁ (c.χ.comp (A.loc v)) z = fun g h => c.cup i j (A.loc v g) (A.loc v h) := by
  obtain ⟨a,ha,da⟩ := hF v i j
  exact ⟨(F v).correction i j a, (F v).lc_correction (A.cont v) i j ha,
    (F v).d_correction i j da⟩

/-- Choose the scalar primitives simultaneously, entry by entry. -/
theorem exists_b (hF : c.PositiveExact F) (inj : InjectiveH₂ A c.χ) :
    ∃ b : Γ → Matrix ι ι R, (∀ i j, LC₁ N (fun g => b g i j)) ∧
      ∀ i j, d₁ c.χ (fun g => b g i j) = c.cup i j := by
  choose b hb db using fun i j =>
    inj _ (c.lc_cup i j) (c.cup_closed i j) (c.local_exact F hF i j)
  exact ⟨fun g => Matrix.of fun i j => b i j g, hb, db⟩

/-- The exact input to Frobenius.Cochain, with L, χ and x unchanged
definitionally. This can be used directly for OldPrimes.Kummer.prepare. -/
noncomputable def cochain (hF : c.PositiveExact F) (inj : InjectiveH₂ A c.χ) :
    Cochain f Γ ι where
  L := c.L
  χ := c.χ
  χ_star := c.χ_star
  sim := c.sim
  x := c.x
  x_mul := c.x_mul
  b := (c.exists_b F hF inj).choose
  b_mul := by
    intro g h i j
    have t := congrFun (congrFun ((c.exists_b F hF inj).choose_spec.2 i j) g) h
    simp only [d₁, cup] at t
    rw [← t]
    abel

theorem lc_b (hF : c.PositiveExact F) (inj : InjectiveH₂ A c.χ) (i j : ι) :
    LC₁ N (fun g => (c.cochain F hF inj).b g i j) :=
  (c.exists_b F hF inj).choose_spec.1 i j

/-- Averaging preserves continuity, so symmetry can also be imposed
before choosing a common finite quotient. -/
theorem exists_symmetric (hF : c.PositiveExact F) (inj : InjectiveH₂ A c.χ)
    {t : R} (half : t + t = 1) :
    ∃ z : Cochain f Γ ι, z.L = c.L ∧ z.χ = c.χ ∧ z.x = c.x ∧ z.Symmetric ∧
      ∀ i j, LC₁ N (fun g => z.b g i j) := by
  let z := c.cochain F hF inj
  refine ⟨z.symmetrize half, rfl, rfl, rfl, z.symmetrize_symmetric half, ?_⟩
  intro i j g
  have b₁ : ∀ᶠ h in N g, z.b h i j = z.b g i j := c.lc_b F hF inj i j g
  have b₂ : ∀ᶠ h in N g, z.b h j i = z.b g j i := c.lc_b F hF inj j i g
  have x₁ : ∀ᶠ h in N g, z.x h i = z.x g i := c.lc_x i g
  have x₂ : ∀ᶠ h in N g, z.x h j = z.x g j := c.lc_x j g
  refine ((b₁.and b₂).and (x₁.and x₂)).mono fun h e => ?_
  simp only [Cochain.symmetrize, Matrix.of_apply, e.1.1, e.1.2, e.2.1, e.2.2]

end Cycles

section Quotient

variable {G : Type*} [Group G] {z : Cochain f Γ ι}

/-- Pull back to the enlarged global group before adding new characters
to the finite representation. -/
def inflate (z : Cochain f Γ ι) [Group D] (π : D →* Γ) : Cochain f D ι where
  L := z.L.comp π
  χ := z.χ.comp π
  χ_star g := z.χ_star _
  sim g := z.sim _
  x g := z.x (π g)
  x_mul g h i := by rw [map_mul]; exact z.x_mul _ _ _
  b g := z.b (π g)
  b_mul g h i j := by rw [map_mul]; exact z.b_mul _ _ _ _

/-- For example, ρ records the action on V and all old scalar characters.
No multiplicativity assumptions on x or b beyond their cochain laws. -/
structure Recording (z : Cochain f Γ ι) (G : Type*) [Group G] where
  ρ : Γ →* G
  action : ∀ g h, ρ g = ρ h → z.L g = z.L h
  scalar : ∀ g h, ρ g = ρ h → z.χ g = z.χ h

namespace Recording

variable (m : Recording z G)

/-- Equality of tuples is a group congruence by the two product laws.
Its identity class is therefore a normal subgroup. -/
def relation : Con Γ where
  r g h := m.ρ g = m.ρ h ∧ z.x g = z.x h ∧ z.b g = z.b h
  iseqv := ⟨fun _ => ⟨rfl,rfl,rfl⟩, fun e => ⟨e.1.symm,e.2.1.symm,e.2.2.symm⟩,
    fun a b => ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩⟩
  mul' := by
    rintro g g' h h' ⟨hg,xg,bg⟩ ⟨hh,xh,bh⟩
    refine ⟨by rw [map_mul, map_mul, hg, hh], ?_, ?_⟩
    · funext i
      rw [z.x_mul, z.x_mul, xg, xh, m.action _ _ hg]
    · ext i j
      rw [z.b_mul, z.b_mul, bg, bh, xg, xh, m.action _ _ hg, m.scalar _ _ hg]

abbrev Q := m.relation.Quotient

def π : Γ →* m.Q := m.relation.mk'

theorem onto : Function.Surjective m.π := Con.mk'_surjective

theorem eq_iff (g h : Γ) : m.π g = m.π h ↔
    m.ρ g = m.ρ h ∧ z.x g = z.x h ∧ z.b g = z.b h := m.relation.eq

/-- Descent of the cochain equations to the quotient after constructing b. -/
def descend : Cochain f m.Q ι where
  L := m.relation.lift z.L fun g h e => m.action g h e.1
  χ := m.relation.lift z.χ fun g h e => m.scalar g h e.1
  χ_star g := Con.induction_on g fun a => z.χ_star a
  sim g := Con.induction_on g fun a => z.sim a
  x g := Con.liftOn g z.x fun _ _ e => e.2.1
  b g := Con.liftOn g z.b fun _ _ e => e.2.2
  x_mul g h := Con.induction_on₂ g h fun a b => z.x_mul a b
  b_mul g h := Con.induction_on₂ g h fun a b => z.b_mul a b

/-- The original finite representation factors through the same projection. -/
def projected : m.Q →* G := m.relation.lift m.ρ fun _ _ e => e.1

theorem projected_comp : m.projected.comp m.π = m.ρ := rfl

theorem recover : inflate m.descend m.π = z := rfl

theorem preserves_symmetry (hs : z.Symmetric) : m.descend.Symmetric :=
  fun g => Con.induction_on g fun a => hs a

theorem value (g : Γ) : m.descend.value (m.π g) = z.value g := rfl

/-- Local constancy of the quotient map, including the b coordinates.
For neighbourhood filters this gives an open kernel. -/
theorem lc_π [Fintype ι] (hρ : LC₁ N m.ρ)
    (hx : ∀ i, LC₁ N (fun g => z.x g i)) (hb : ∀ i j, LC₁ N (fun g => z.b g i j)) :
    LC₁ N m.π := by
  have tx : LC₁ N z.x := lc_tuple _ hx
  have tb : LC₁ N (fun g i j => z.b g i j) :=
    lc_tuple _ (fun i => lc_tuple _ (hb i))
  intro g
  refine ((hρ g).and ((tx g).and (tb g))).mono fun h e => (m.eq_iff h g).mpr ?_
  exact ⟨e.1, e.2.1, Matrix.ext fun i j => congrFun (congrFun e.2.2 i) j⟩

/-- The coordinates give an injection into the product, even if their
joint image is proper. -/
def tuple : m.Q ↪ G × (ι → W) × (ι → ι → R) where
  toFun q := Con.liftOn q (fun g => (m.ρ g, z.x g, fun i j => z.b g i j)) (by
    intro g h e

    rw [e.1,e.2.1,e.2.2])
  inj' := by
    intro a b
    obtain ⟨g,rfl⟩ := m.onto a
    obtain ⟨h,rfl⟩ := m.onto b
    change (m.ρ g, z.x g, fun i j => z.b g i j) = (m.ρ h, z.x h, fun i j => z.b h i j) → _
    rw [Prod.mk.injEq, Prod.mk.injEq, m.eq_iff]
    exact fun e => ⟨e.1, e.2.1, Matrix.ext fun i j => congrFun (congrFun e.2.2 i) j⟩

variable [Finite G] [Finite W] [Finite R] [Finite ι]

theorem finite : Finite m.Q := Finite.of_injective m.tuple m.tuple.injective

/-- With |W| = |R|² this gives the factor |R|^(2d+d²) after the
action and old characters have been recorded. -/
theorem degree :
    Nat.card m.Q ≤ Nat.card G *
      (Nat.card W ^ Nat.card ι * Nat.card R ^ (Nat.card ι * Nat.card ι)) := by
  simpa only [Nat.card_prod, Nat.card_fun, pow_mul] using
    Nat.card_le_card_of_injective m.tuple m.tuple.injective

end Recording

/-- Starting with the continuous cycles on Γ, choose primitives there,
pull them back along π and descend to a finite group recording ρ.
Taking π to be the identity gives the old quotient itself. Taking π
to be restriction from a larger global group allows ρ to include new
characters. Neither of those two quotients enters the H² hypothesis. -/
theorem Cycles.finite_model [Finite G] [Finite W] [Finite R] [Fintype ι]
    (c : Cycles f ι N) {A : Places S Γ N} (F : ∀ v, c.Fibre (A.loc v))
    (hF : c.PositiveExact F) (inj : InjectiveH₂ A c.χ) {t : R} (half : t + t = 1)
    [Group D] {M : D → Filter D} (π : D →* Γ)
    (cont : ∀ g, Tendsto π (M g) (N (π g))) (ρ : D →* G) (hρ : LC₁ M ρ)
    (action : ∀ g h, ρ g = ρ h → c.L (π g) = c.L (π h))
    (scalar : ∀ g h, ρ g = ρ h → c.χ (π g) = c.χ (π h)) :
    ∃ (b : Cochain f Γ ι) (m : Recording (inflate b π) G),
      b.L = c.L ∧ b.χ = c.χ ∧ b.x = c.x ∧ b.Symmetric ∧
      (∀ i j, LC₁ N (fun g => b.b g i j)) ∧
      Finite m.Q ∧ Function.Surjective m.π ∧ LC₁ M m.π ∧
      m.projected.comp m.π = ρ ∧ inflate m.descend m.π = inflate b π ∧
      m.descend.Symmetric ∧ Nat.card m.Q ≤ Nat.card G *
        (Nat.card W ^ Nat.card ι * Nat.card R ^ (Nat.card ι * Nat.card ι)) := by
  obtain ⟨b,hL,hχ,hx,hs,hb⟩ := c.exists_symmetric F hF inj half
  let m : Recording (inflate b π) G :=
    ⟨ρ, fun g h e => by simpa only [inflate, MonoidHom.comp_apply, hL] using action g h e,
      fun g h e => by simpa only [inflate, MonoidHom.comp_apply, hχ] using scalar g h e⟩
  refine ⟨b, m, hL, hχ, hx, hs, hb, m.finite, m.onto, m.lc_π hρ ?_ ?_,
    m.projected_comp, m.recover, m.preserves_symmetry (fun g => hs (π g)), m.degree⟩
  · intro i g
    have tx : LC₁ N (fun h => b.x h i) := by rw [hx]; exact c.lc_x i
    exact (cont g).eventually (tx _)
  · exact fun i j g => (cont g).eventually (hb i j _)

end Quotient
end Selmer.Primitive

#print axioms Selmer.Primitive.InjectiveH₂.extend
#print axioms Selmer.Primitive.Cycles.cup_closed
#print axioms Selmer.Primitive.Cycles.Fibre.d_correction
#print axioms Selmer.Primitive.Cycles.local_exact
#print axioms Selmer.Primitive.Cycles.exists_b
#print axioms Selmer.Primitive.Cycles.cochain
#print axioms Selmer.Primitive.Cycles.exists_symmetric
#print axioms Selmer.Primitive.Recording.recover
#print axioms Selmer.Primitive.Recording.lc_π
#print axioms Selmer.Primitive.Recording.degree
#print axioms Selmer.Primitive.Cycles.finite_model
