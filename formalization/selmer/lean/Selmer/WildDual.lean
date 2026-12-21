import Selmer.WildTower
import Selmer.RowsPlaces

/-!
# The residual dimension from the ambient local Tate pairing

A geometric point produces a nonzero positive class. The positive
image is proper, since it is pointwise isotropic and the ambient
pairing is nondegenerate. Thus only the ambient two-dimensional Euler
calculation is needed. All cohomology groups use the existing local
quotients of continuous cochains.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter Primitive Bar ContinuousFibre FibreSubgroup Module
open ResidualRows (placeCycles placeBoundaries PlaceH1 placeImage)

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
  {L : G →* Module.End k V} {N : G → Filter G}

section Comparison
variable (P : Positive L N)

/-- The positive cohomology classes in the placewise quotient of RowsPlaces. -/
def placeProjection : PositiveH1 P →ₗ[k] PlaceH1 L N :=
  let j : positiveCycles P →ₗ[k] placeCycles L N :=
    { toFun := fun a => ⟨a.val,a.property.1.1,a.property.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (positiveBoundaries P).liftQ ((placeBoundaries L N).mkQ ∘ₗ j) (by
    rintro x ⟨w,_,hw⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,hw.symm⟩)

theorem projection_range : LinearMap.range (placeProjection P) = placeImage L N P.u1 := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨a,rfl⟩ := (positiveBoundaries P).mkQ_surjective u
    exact ⟨⟨a.val,a.property.1.1,a.property.1.2⟩,a.property.2,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(positiveBoundaries P).mkQ ⟨a.val,⟨a.property.1,a.property.2⟩,ha⟩,rfl⟩

theorem projection_injective (ok : AtPlace P) : Function.Injective (placeProjection P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨a,rfl⟩ := (positiveBoundaries P).mkQ_surjective x
  let z : placeCycles L N := ⟨a.val,a.property.1.1,a.property.1.2⟩
  change (placeBoundaries L N).mkQ z = 0 → _
  intro h
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  apply ok.one
  rw [map_zero]
  exact (class_zero (forgetPositive P a)).mpr ⟨w,hw.symm⟩

theorem projection_dimension (ok : AtPlace P) :
    finrank k (placeImage L N P.u1) = finrank k (PositiveH1 P) := by
  rw [← projection_range]
  exact (LinearEquiv.ofInjective _ (projection_injective P ok)).finrank_eq.symm

end Comparison

section Plane
variable {U D : Type*} [AddCommGroup U] [Module k U] [AddCommGroup D] [Module k D]

theorem line_in_plane (i : U →ₗ[k] D) (inj : Function.Injective i)
    (proper : ¬ Function.Surjective i) (dim : finrank k D = 2) (x : U) (nz : x ≠ 0) :
    finrank k U = 1 := by
  haveI : FiniteDimensional k D := .of_finrank_eq_succ dim
  haveI := Module.Finite.of_injective i inj
  have pos := (finrank_pos_iff (R := k) (M := U)).mpr ⟨x,0,nz⟩
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have ne : finrank k U ≠ finrank k D :=
    fun he => proper ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp inj)
  omega

end Plane

section Duality
variable [StarRing k] (pair : Translation.Form k V)
  (U : Submodule k V) (stable : ∀ g x, x ∈ U → L g x ∈ U) (mul : MulCont N) (act : LC₁ N L)
  (isotropic : ∀ x ∈ U, ∀ y ∈ U, pair.pair x y = 0)
  (χ : G →* k) (sim : ∀ g x y, pair.pair (L g x) (L g y) = χ g * pair.pair x y)
  (inv : (G → G → k) →ₗ[k] k) (kill : ∀ b, LC₁ N b → inv (s1 χ b) = 0)
  (dual : ∀ a : placeCycles L N,
    (∀ b : placeCycles L N, inv (cup11 pair L a.val b.val) = 0) → ∃ w, a.val = d0 L w)

include isotropic sim kill dual in
/-- A nonzero ordinary class cannot pair trivially with the entire local H¹.
For two positive cocycles the cup product already vanishes on cochains. -/
theorem positive_proper (a : PositiveH1 (Positive.ordinary mul act U stable))
    (nz : positiveMap (Positive.ordinary mul act U stable) a ≠ 0) :
    ¬ Function.Surjective (placeProjection (Positive.ordinary mul act U stable)) := by
  let P := Positive.ordinary mul act U stable
  intro onto
  obtain ⟨c,rfl⟩ := (positiveBoundaries P).mkQ_surjective a
  let x : placeCycles L N := ⟨c.val,c.property.1.1,c.property.1.2⟩
  have hx : ∀ g, x.val g ∈ U := (show c.val ∈ values1 U N from c.property.2).2
  apply nz
  apply (class_zero (forgetPositive P c)).mpr
  obtain ⟨w,hw⟩ := dual x (by
    intro b
    obtain ⟨z,hz⟩ := onto ((placeBoundaries L N).mkQ b)
    obtain ⟨d,rfl⟩ := (positiveBoundaries P).mkQ_surjective z
    let y : placeCycles L N := ⟨d.val,d.property.1.1,d.property.1.2⟩
    have hy : ∀ g, y.val g ∈ U := (show d.val ∈ values1 U N from d.property.2).2
    change (placeBoundaries L N).mkQ y = (placeBoundaries L N).mkQ b at hz
    obtain ⟨v,hv⟩ := (Submodule.Quotient.eq (placeBoundaries L N)).mp hz.symm
    change b.val - y.val = d0 L v at hv
    have ex : b.val = d0 L v + y.val := by rw [← hv,sub_add_cancel]
    have lc : LC₁ N (cup10 pair L x.val v) := by
      intro g
      exact ((x.property.1 g).and (act g)).mono fun _ e => by simp only [cup10,e.1,e.2]
    have hk := kill _ lc
    rw [leibniz10 _ _ _ sim,x.property.2] at hk
    have eq : cup20 pair L 0 v - cup11 pair L x.val (d0 L v) =
        -cup11 pair L x.val b.val := by
      rw [ex]
      funext g h
      simp only [Pi.sub_apply,Pi.neg_apply,cup20,cup11,Pi.zero_apply,pair.zero_left,
        Pi.add_apply,map_add,Bar.add_right,isotropic _ (hx g) _ (stable g _ (hy h)),
        add_zero,zero_sub]
    rwa [eq,map_neg,neg_eq_zero] at hk)
  exact ⟨w,hw.symm⟩

end Duality
namespace Reduction

variable {R D A B : Type*} [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] [AddCommGroup B] {J : G →* Module.End R D}
  {M : G →* AddMonoid.End A} {π : R} {E : Embedding J M}
  {H : Subgroup G} {W : Submodule R D} {F : Division π N E}
  (C : Reduction F H B W) {f : R →+* k} (X : GlobalTorsion.Sequence f π L J)
  (q : Function.Surjective f) [StarRing k] (pair : Translation.Form k V)
  (dimV : finrank k V = 2) (nonzero : ∃ y, C.σ y = 0 ∧ y ≠ 0)
  (alt : ∀ x, pair.pair x x = 0)

include dimV nonzero alt in
/-- A nonzero reduced point killed by σ makes the formal subspace proper
inside the residual plane. It is therefore isotropic. -/
theorem isotropic : ∀ x ∈ line X q W, ∀ y ∈ line X q W, pair.pair x y = 0 := by
  let U := line X q W
  have proper : ¬ Function.Surjective U.subtype := by
    intro onto
    obtain ⟨b,hb,nz⟩ := nonzero
    obtain ⟨a,ha,ea⟩ := C.lift b hb
    obtain ⟨x,rfl⟩ := (X.exactness a).mp ha
    obtain ⟨w,rfl⟩ := onto x
    exact nz (ea.symm.trans ((C.formal _).mp w.property))
  intro x hx y hy
  by_cases h : y = 0
  · rw [h,pair.zero_right]
  let u : U := ⟨y,hy⟩
  have nz : u ≠ 0 := fun hu => h (congrArg Subtype.val hu)
  have dim := line_in_plane U.subtype U.subtype_injective proper dimV u nz
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) u nz).mp dim ⟨x,hx⟩
  rw [← show a • y = x from congrArg Subtype.val ha,pair.smul,alt,mul_zero]

variable [H.Normal] [Finite V] (mul : MulCont N) (comp : Compact N) (point : Point F)
  (χ : G →* k) (sim : ∀ g x y, pair.pair (L g x) (L g y) = χ g * pair.pair x y)
  (inv : (G → G → k) →ₗ[k] k) (kill : ∀ b, LC₁ N b → inv (s1 χ b) = 0)
  (dual : ∀ a : placeCycles L N,
    (∀ b : placeCycles L N, inv (cup11 pair L a.val b.val) = 0) → ∃ w, a.val = d0 L w)
  (euler : finrank k (PlaceH1 L N) = 2)

include dimV nonzero alt comp point sim kill dual euler in
/-- The dimension input to ordinary control follows from the ordinary
reduction, the point test and the full residual local Tate pairing. -/
theorem positive_dimension : finrank k (PositiveH1 (C.positive X q mul)) = 1 := by
  obtain ⟨x,hx,kx⟩ := F.nonzero X point
  obtain ⟨a,ha⟩ := (C.residual_test X q mul x).mpr (C.le_ordinary comp X.divide kx)
  have hit : positiveMap (C.positive X q mul) a ≠ 0 := ha.symm ▸ hx
  have nz : a ≠ 0 := fun e => hit (by rw [e,map_zero])
  have ok := (Ordinary.comparisons _ _ _ (C.control X q mul X.divide ⟨1,(pow_one π).symm⟩)).1
  have proper := positive_proper pair (line X q W) (C.line_stable X q) mul
    (finite_action (F := F) X) (C.isotropic X q pair dimV nonzero alt)
    χ sim inv kill dual a hit
  exact line_in_plane _ (projection_injective _ ok) proper euler a nz

include dimV nonzero alt comp point sim kill dual euler in
/-- The numerical condition in the placewise residual comparison. -/
theorem half_dimension :
    finrank k (PlaceH1 L N) = 2 * finrank k (placeImage L N (C.positive X q mul).u1) := by
  have ok := (Ordinary.comparisons _ _ _ (C.control X q mul X.divide ⟨1,(pow_one π).symm⟩)).1
  rw [euler,projection_dimension _ ok,
    C.positive_dimension X q pair dimV nonzero alt mul comp point χ sim inv kill dual euler,
    mul_one]

end Reduction
section Tower
open KummerControl
variable {R D A T : Type*} [CommRing R] [AddCommGroup D] [Module R D] [AddCommGroup A]
  [AddCommGroup T] [Module R T] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {Lᵢ : G →* Module.End R T} {π : R} {E : Embedding J M}
  {Y : Tower π Lᵢ N M} (P : Y.Points E)
  {S V' : Type*} [CommRing S] [AddCommGroup V'] [Module S V'] {m : ℕ}
  {f : R →+* S} {L' : G →* Module.End S V'}
  (Q : Level π m Lᵢ L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (identify : ∀ t, Y.t m t = E.i (X.i (Q.p t))) (hm : 0 < m)
  [Nontrivial V] (Q₀ : Level π 1 Lᵢ L)
  {B : Type*} [AddCommGroup B] {H : Subgroup G} [H.Normal]
  {W : Submodule R D} (C : Reduction (division P Q X identify hm) H B W)
  [Finite V] [Finite V'] (q : Function.Surjective f)
  (mul : MulCont N) (comp : Compact N)
  {p : ℕ} (hp : Irreducible p) (lat : LatticeAt p (rational M)) (cyc : (Y.φ + 1) ^ p = 1)
  [StarRing k] (pair : Translation.Form k V)
  (dimV : finrank k V = 2) (nonzero : ∃ y, C.σ y = 0 ∧ y ≠ 0)
  (alt : ∀ x, pair.pair x x = 0)
  (χ : G →* k) (sim : ∀ g x y, pair.pair (L g x) (L g y) = χ g * pair.pair x y)
  (inv : (G → G → k) →ₗ[k] k) (kill : ∀ b, LC₁ N b → inv (s1 χ b) = 0)
  (dual : ∀ a : placeCycles L N,
    (∀ b : placeCycles L N, inv (cup11 pair L a.val b.val) = 0) → ∃ w, a.val = d0 L w)
  (euler : finrank k (PlaceH1 L N) = 2)

include Q₀ comp hp lat cyc dimV nonzero alt sim kill dual euler in
/-- Specialization using only the ambient Euler and Tate tests.
The second output supplies the placewise half-dimension input. -/
theorem tower_ordinary_dual :
    Ordinary X (C.positive X q mul) P.infinite ∧
      finrank k (PlaceH1 L N) = 2 * finrank k (placeImage L N
        (C.positive (residual P Q X identify hm Q₀) Q₀.surj mul).u1) := by
  have point := (division P Q X identify hm).point hp lat cyc
  let Z := residual P Q X identify hm Q₀
  have dim := C.positive_dimension Z Q₀.surj pair dimV nonzero alt mul comp point
    χ sim inv kill dual euler
  exact ⟨tower_ordinary P Q X identify hm Q₀ C q mul comp hp lat cyc dim,
    C.half_dimension Z Q₀.surj pair dimV nonzero alt mul comp point χ sim inv kill dual euler⟩

end Tower
end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.projection_range
#print axioms Selmer.KummerPreimage.Wild.projection_injective
#print axioms Selmer.KummerPreimage.Wild.projection_dimension
#print axioms Selmer.KummerPreimage.Wild.line_in_plane
#print axioms Selmer.KummerPreimage.Wild.positive_proper

#print axioms Selmer.KummerPreimage.Wild.Reduction.isotropic
#print axioms Selmer.KummerPreimage.Wild.Reduction.positive_dimension
#print axioms Selmer.KummerPreimage.Wild.Reduction.half_dimension

#print axioms Selmer.KummerPreimage.Wild.tower_ordinary_dual
