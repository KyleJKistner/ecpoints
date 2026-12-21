import Selmer.DirichletCharacters

/-!
# Chinese remaindering the cyclotomic levels

For an arbitrary finite set of rational primes and arbitrary exponents,
including zero, reduction gives a ring isomorphism and an isomorphism
on units. We obtain the one-modulus version of factorization and the
joint inertia image theorem from the prime-power versions.

The ring argument uses uniqueness of a simultaneous residue followed
by equality of the two finite cardinalities.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.DirichletCharacters
open Primitive Filter

private theorem prime_coprime {p q : ℕ} (hp : Prime p) (hq : Prime q)
    (ne : p ≠ q) : p.Coprime q := by
  have g := Nat.gcd_dvd_left p q
  have h := Nat.gcd_dvd_right p q
  rcases hp.irreducible.dvd_iff.mp g with hu|ha
  · exact Nat.isUnit_iff.mp hu
  have d := ha.dvd.trans h
  exact (ne (Nat.dvd_antisymm d (hp.irreducible.dvd_symm hq.irreducible d))).elim

private theorem simultaneous {ι : Type*} (m : ι → ℕ)
    (coprime : ∀ i j, i ≠ j → (m i).Coprime (m j)) {x y : ℕ}
    (eq : ∀ i, Nat.ModEq (m i) x y) (s : Finset ι) :
    Nat.ModEq (∏ i ∈ s, m i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Nat.modEq_one
  | @insert i s hi ih =>
    have h : (m i).Coprime (∏ j ∈ s, m j) :=
      Finset.prod_induction m (Nat.Coprime (m i))
        (fun _ _ ha hb => ha.mul_right hb) (Nat.coprime_one_right _)
        (fun j hj => coprime i j (by rintro rfl; exact hi hj))
    rw [Finset.prod_insert hi]
    exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨eq i,ih⟩

private theorem rep {n : ℕ} (hn : n ≠ 0) (x : ZMod n) :
    ∃ a : ℕ, (a : ZMod n) = x := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    change Fin (n+1) at x
    refine ⟨x.val,?_⟩
    change (x.val : Fin (n+1)) = x
    rw [Fin.ext_iff,Fin.val_natCast,Nat.mod_eq_of_lt x.isLt]

private theorem cast_eq {n : ℕ} (hn : n ≠ 0) (x y : ℕ) :
    (x : ZMod n) = y ↔ Nat.ModEq n x y := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    change (x : Fin (n+1)) = (y : Fin (n+1)) ↔ _
    rw [Fin.ext_iff,Fin.val_natCast,Fin.val_natCast]
    rfl

section CRT
variable {ι : Type*} [Fintype ι] (m : ι → ℕ) (nz : ∀ i, m i ≠ 0)

include nz in
private theorem total_ne : (∏ i, m i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)

private def reduce (x : ZMod (∏ i, m i)) (i : ι) : ZMod (m i) :=
  ((rep (total_ne m nz) x).choose : ZMod (m i))

private theorem reduce_cast (a : ℕ) (i : ι) :
    reduce m nz a i = (a : ZMod (m i)) := by
  apply (cast_eq (nz i) _ _).mpr
  apply Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  exact (cast_eq (total_ne m nz) _ _).mp (rep (total_ne m nz) (a : ZMod _)).choose_spec

private def ringMap : ZMod (∏ i, m i) →+* (∀ i, ZMod (m i)) where
  toFun := reduce m nz
  map_zero' := by
    funext i
    simpa only [Nat.cast_zero] using reduce_cast m nz 0 i
  map_one' := by
    funext i
    simpa only [Nat.cast_one] using reduce_cast m nz 1 i
  map_add' := by
    intro x y
    obtain ⟨a,rfl⟩ := rep (total_ne m nz) x
    obtain ⟨b,rfl⟩ := rep (total_ne m nz) y
    funext i
    rw [Pi.add_apply,← Nat.cast_add,reduce_cast,reduce_cast,reduce_cast,Nat.cast_add]
  map_mul' := by
    intro x y
    obtain ⟨a,rfl⟩ := rep (total_ne m nz) x
    obtain ⟨b,rfl⟩ := rep (total_ne m nz) y
    funext i
    rw [Pi.mul_apply,← Nat.cast_mul,reduce_cast,reduce_cast,reduce_cast,Nat.cast_mul]

private theorem ring_bijective (co : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    Function.Bijective (ringMap m nz) := by
  classical
  letI : ∀ i, NeZero (m i) := fun i => ⟨nz i⟩
  letI : NeZero (∏ i, m i) := ⟨total_ne m nz⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := rep (total_ne m nz) x
    obtain ⟨b,rfl⟩ := rep (total_ne m nz) y
    apply (cast_eq (total_ne m nz) _ _).mpr
    apply simultaneous m co
    intro i
    apply (cast_eq (nz i) _ _).mp
    rw [← reduce_cast m nz, ← reduce_cast m nz b]
    exact congrFun e i
  · simp only [Fintype.card_pi,ZMod.card]

end CRT


/-- Passing from units of the product to the product of unit groups. -/
private def productUnits {ι : Type*} (A : ι → Type*) [∀ i, CommMonoid (A i)] :
    (∀ i, A i)ˣ ≃* (∀ i, (A i)ˣ) where
  toFun u i := ⟨u.val i,u.inv i,congrFun u.val_inv i,congrFun u.inv_val i⟩
  invFun v := ⟨fun i => (v i).val,fun i => (v i).inv,
    funext fun i => (v i).val_inv,funext fun i => (v i).inv_val⟩
  left_inv _ := Units.ext rfl
  right_inv _ := funext fun _ => Units.ext rfl
  map_mul' _ _ := funext fun _ => Units.ext rfl

namespace Data
variable {Γ S : Type*} [Group Γ] {N : Γ → Filter Γ}
  {P : Places S Γ N} (T : Data P) (n : T.primes → ℕ)

def modulus : ℕ := ∏ p : T.primes, p.val ^ n p

theorem modulus_pos : 0 < T.modulus n :=
  Nat.pos_of_ne_zero (total_ne _ (fun p => pow_ne_zero (n p) (T.prime p).ne_zero))

/-- The Chinese remainder isomorphism by actual coordinate reduction. -/
def crtRing : ZMod (T.modulus n) ≃+* (∀ p : T.primes, ZMod (p.val ^ n p)) :=
  RingEquiv.ofBijective _ (ring_bijective (fun p : T.primes => p.val ^ n p)
    (fun p => pow_ne_zero _ (T.prime p).ne_zero)
    (fun p q h => (prime_coprime (T.prime p) (T.prime q)
      (fun e => h (Subtype.ext e))).pow _ _))

theorem crtRing_cast (a : ℕ) (p : T.primes) :
    T.crtRing n a p = (a : ZMod (p.val ^ n p)) :=
  reduce_cast (fun q : T.primes => q.val ^ n q) (fun q => pow_ne_zero _ (T.prime q).ne_zero) a p

/-- The ordinary Dirichlet group in the prime-power coordinates used
for the inertia calculation. -/
def crt : (ZMod (T.modulus n))ˣ ≃* T.UnitsAt n :=
  (Units.mapEquiv (T.crtRing n).toMulEquiv).trans
    (productUnits (fun p : T.primes => ZMod (p.val ^ n p)))

theorem crt_apply (x : (ZMod (T.modulus n))ˣ) (p : T.primes) :
    (T.crt n x p).val = T.crtRing n x.val p := rfl

/-- The cyclotomic character at the combined modulus. -/
def combined : Γ →* (ZMod (T.modulus n))ˣ :=
  (T.crt n).symm.toMonoidHom.comp (T.level n)

theorem combined_apply (g : Γ) :
    T.crt n (T.combined n g) = T.level n g := (T.crt n).apply_symm_apply _

theorem combined_image : T.inertial.map (T.combined n) = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨g,hg,he⟩ := T.lift n (T.crt n u)
  exact Subgroup.mem_map.mpr ⟨g,hg,(T.crt n).injective ((T.combined_apply n g).trans he)⟩

/-- Explicit factorization through a single classical Dirichlet group. -/
theorem dirichlet {A : Type*} [AddCommGroup A] (kw : T.KroneckerWeber A)
    (f : Γ →* Multiplicative A) (lc : LC₁ N f) (fin : (Set.range f).Finite) :
    ∃ d, ∃ φ : (ZMod (T.modulus d))ˣ →* Multiplicative A,
      φ.comp (T.combined d) = f := by
  obtain ⟨d,φ,h⟩ := kw f lc fin
  refine ⟨d,φ.comp (T.crt d).toMonoidHom, ?_⟩
  apply MonoidHom.ext
  intro g
  change φ (T.crt d (T.combined d g)) = _
  rw [T.combined_apply]
  exact MonoidHom.ext_iff.mp h g

/-- Conversely one may take the single-modulus formulation as input. -/
theorem of_dirichlet {A : Type*} [AddCommGroup A]
    (kw : ∀ f : Γ →* Multiplicative A, LC₁ N f → (Set.range f).Finite →
      ∃ d, ∃ φ : (ZMod (T.modulus d))ˣ →* Multiplicative A,
        φ.comp (T.combined d) = f) :
    T.KroneckerWeber A := by
  intro f lc fin
  obtain ⟨d,φ,h⟩ := kw f lc fin
  exact ⟨d,φ.comp (T.crt d).symm.toMonoidHom,h⟩

end Data
end Selmer.DirichletCharacters

#print axioms Selmer.DirichletCharacters.Data.crtRing
#print axioms Selmer.DirichletCharacters.Data.crtRing_cast
#print axioms Selmer.DirichletCharacters.Data.crt
#print axioms Selmer.DirichletCharacters.Data.combined_image
#print axioms Selmer.DirichletCharacters.Data.dirichlet
#print axioms Selmer.DirichletCharacters.Data.of_dirichlet

