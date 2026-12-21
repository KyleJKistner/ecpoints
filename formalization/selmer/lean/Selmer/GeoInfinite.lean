import Selmer.GeoTower

/-!
# The geometric infinite condition and divisibility

Finite geometric orbits give a uniform exponent for the values of a
geometrically principal cocycle. A single positive finite level identifies
the entire kernel of the isogeny inside the primary module. This permits
division of infinite Kummer classes by dividing their geometric primitives.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.KummerPreimage
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} {J : G →* Module.End R D}

theorem finite_exponent {C : Type*} (f : ℕ → C → Prop)
    (mono : ∀ i j x, f i x → f (j+i) x)
    (s : Set C) (fin : s.Finite) (exists_pow : ∀ x ∈ s, ∃ n, f n x) :
    ∃ n, ∀ x ∈ s, f n x := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨i,hi⟩ := exists_pow a (Set.mem_insert a s)
    obtain ⟨j,hj⟩ := ih fun x hx => exists_pow x (Set.mem_insert_of_mem a hx)
    refine ⟨i+j,?_⟩
    rintro x (rfl | hx)
    · rw [add_comm]
      exact mono i j _ hi
    · exact mono j i x (hj x hx)

namespace Tower
variable (W : Tower π L N M)

def FixedFinite : Prop :=
  {a | (∀ g, M g a = a) ∧ ∃ m : ℕ, (W.φ ^ m) a = 0}.Finite

theorem FixedFinite.bound (h : W.FixedFinite) : W.FixedBound := by
  obtain ⟨n,hn⟩ := finite_exponent (fun n a => (W.φ ^ n) a = 0)
    (fun i j a ha => by
      dsimp only at ha ⊢
      rw [pow_add]
      change (W.φ ^ j) ((W.φ ^ i) a) = 0
      rw [ha,map_zero]) _ h (fun _ hx => hx.2)
  exact ⟨n,fun a ha h' => hn a ⟨ha,h'⟩⟩

theorem onto_torsion (m : ℕ) (a : A) (ha : (W.φ ^ m) a = 0) :
    ∃ x, W.t m x = a := by
  obtain ⟨b,hb,step⟩ := W.divisions m a
  have h : b 0 = 0 := by rw [← W.down b step m,hb,ha]
  obtain ⟨x,hx⟩ := W.complete b (fun n => (W.down b step n).trans h) step
  exact ⟨x,(hx m).trans hb⟩

/-- Geometric points and the primary torsion module. No action of R
on all geometric points is required. -/
structure Points (E : Embedding J M) : Prop where
  digits : Digits π
  compat : W.Compatible
  scalar : ∀ x, E.i (π • x) = W.φ (E.i x)
  primary : ∀ x : D, ∃ n : ℕ, π ^ n • x = 0
  finite : ∀ a, (Set.range fun g => M g a).Finite
  torsion : W.FixedFinite

namespace Points

variable {W} {E : Embedding J M} (P : W.Points E)

include P in
theorem bound (b : G → D) (h : Principal M (E.i ∘ b)) :
    ∃ n : ℕ, ∀ g, π ^ n • b g = 0 := by
  obtain ⟨a,ha⟩ := h
  have fin : (Set.range b).Finite := by
    apply Set.Finite.of_finite_image _ E.injective.injOn
    rw [← Set.range_comp,← ha]
    exact ((P.finite a).image (fun y => y-a)).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,⟨g,rfl⟩,rfl⟩)
  obtain ⟨n,hn⟩ := finite_exponent (fun n x => π ^ n • x = 0)
    (fun i j x hx => by dsimp only at hx ⊢; rw [pow_add,mul_smul,hx,smul_zero]) _ fin (fun x _ => P.primary x)
  exact ⟨n,fun g => hn _ ⟨g,rfl⟩⟩

def infiniteCycles : Submodule R (cycles J N) where
  carrier := {b | Principal M (E.i ∘ b.val)}
  zero_mem' := by
    rw [Set.mem_setOf,show E.i ∘ (0 : cycles J N).val = 0 from funext fun _ => map_zero _]
    exact Principal.zero M
  add_mem' := by
    intro b c hb hc
    rw [Set.mem_setOf,show E.i ∘ (b+c).val = E.i ∘ b.val + E.i ∘ c.val from
      funext fun _ => map_add _ _ _]
    exact Principal.add hb hc
  smul_mem' := by
    intro r b hb
    obtain ⟨n,hn⟩ := P.bound b.val hb
    exact Principal.scale P.digits W.φ W.commute E.i P.scalar n b.val hb
      (fun g s => by rw [smul_comm,hn,smul_zero,map_zero]) r

def infinite := P.infiniteCycles.map (boundaries J N).mkQ

theorem mem_infinite (b : cycles J N) :
    (boundaries J N).mkQ b ∈ P.infinite ↔ Principal M (E.i ∘ b.val) := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact E.congr b c h.symm hc
  · exact fun h => ⟨b,h,rfl⟩

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L' : G →* Module.End S V} {m : ℕ} {f : R →+* S}
  (Q : Level π m L L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (identify : ∀ t, W.t m t = E.i (X.i (Q.p t)))

include identify in
theorem reduction (x : H1 L' N) :
    (∃ z ∈ W.integral P.digits P.compat, Q.mapH N z = x) ↔ X.mapH N x ∈ P.infinite :=
  W.reduction_iff Q X E identify (W.mem_integral P.digits P.compat) P.mem_infinite x

include P identify in
theorem divide_point (hm : 0 < m) (a : A) (x : D) (h : W.φ a = E.i x) :
    ∃ y, E.i y = a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨z,hz⟩ := X.divide x
  rw [pow_succ',mul_smul] at hz
  let d := π ^ n • z
  have hd : W.φ (a - E.i d) = 0 := by
    rw [map_sub,h,← P.scalar,show π • d = x from hz,sub_self]
  have hkill : (W.φ ^ (n+1)) (a - E.i d) = 0 := by
    rw [pow_succ]
    change (W.φ ^ n) (W.φ (a - E.i d)) = 0
    rw [hd,map_zero]
  obtain ⟨t,ht⟩ := W.onto_torsion _ _ hkill
  exact ⟨X.i (Q.p t) + d,by rw [map_add,← identify,ht,sub_add_cancel]⟩

include identify in
theorem divisible (hm : 0 < m) (x : H1 J N) (hx : x ∈ P.infinite) :
    ∃ y ∈ P.infinite, π • y = x := by
  obtain ⟨b,rfl⟩ := (boundaries J N).mkQ_surjective x
  obtain ⟨a,ha⟩ := (P.mem_infinite b).mp hx
  obtain ⟨z,hz⟩ := W.surj a
  have hz' (g : G) : W.φ (delta M z g) = E.i (b.val g) := by
    simp only [delta,map_sub,W.commute,hz]
    exact congrFun ha g
  choose c hc using fun g => P.divide_point Q X identify hm _ _ (hz' g)
  have lc : LC₁ N c := fun g => (W.orbit z g).mono fun j hj => E.injective (by
    rw [hc,hc,delta,delta,show M j z = M g z from hj])
  have closed : d1 J c = 0 := by
    funext g j
    apply E.injective
    simp only [d1,Pi.zero_apply,map_add,map_sub,map_zero,E.act,hc,delta,map_mul]
    change M g (M j z) - M g z - (M g (M j z) - z) + (M g z - z) = 0
    abel
  let u : cycles J N := ⟨c,lc,closed⟩
  refine ⟨(boundaries J N).mkQ u,(P.mem_infinite u).mpr ⟨z,funext fun g => (hc g).symm⟩,?_⟩
  rw [← map_smul]
  exact congrArg _ (Subtype.ext (funext fun g => E.injective
    (show E.i (π • c g) = E.i (b.val g) by rw [P.scalar,hc,hz'])))

end Points
end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Tower.FixedFinite.bound
#print axioms Selmer.KummerPreimage.Tower.onto_torsion
#print axioms Selmer.KummerPreimage.Tower.Points.mem_infinite
#print axioms Selmer.KummerPreimage.Tower.Points.reduction
#print axioms Selmer.KummerPreimage.Tower.Points.divisible
