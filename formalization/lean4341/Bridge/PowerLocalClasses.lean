import Bridge.PowerLocalControl

/-!
# The effective-prime criterion inside local cohomology

For the archive's geometric rank-zero positive condition, identify the
unramified subspace with the kernel of the actual restriction map to
inertia. Both widths use the same argument for the ineffective case.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace ECPoints.PowerLocal
open Selmer Bar KummerControl KummerPreimage FibreSubgroup
open Cyclo WidthTwo ContinuousFibre

section General
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {N : G → Filter G}
  {L' : G →* Module.End (ZMod p) (Fin 2 → ZMod p)}
  {I : Subgroup G} {f τ : G} (gen : GoodPlace.Generates N I f)
  (hτ : τ ∈ I) (inert : ∀ u ∈ I, ∀ x, L' u x = x)
  (Y : Positive L' N)

theorem zero_vec (x : Fin 2 → ZMod p) : (x 0,x 1) = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro rfl
    rfl

include gen hτ inert in
theorem unramified_of_pairs
    (detect : ∀ z : cycles L' N, (boundaries L' N).mkQ z ∈ LinearMap.range (positiveMap Y) →
      z.val τ = 0 → ∀ u ∈ I, z.val u = 0)
    (pairs : positivePairs f τ Y = ↑(U (ZMod p))) :
    LinearMap.range (positiveMap Y) = LinearMap.ker (AllPlaces.onSubgroup L' N I) := by
  have key (z : cycles L' N) (hz : (boundaries L' N).mkQ z ∈ LinearMap.range (positiveMap Y)) :
      ∀ u ∈ I, z.val u = 0 := by
    have h : read f τ z ∈ positivePairs f τ Y := ⟨z,hz,rfl⟩
    rw [pairs] at h
    exact detect z hz ((zero_vec _).mp ((mem_U _).mp h))
  ext x
  obtain ⟨z,rfl⟩ := (boundaries L' N).mkQ_surjective x
  rw [LinearMap.mem_ker,GoodPlace.unramified_iff inert]
  refine ⟨key z,fun hz => ?_⟩
  have h : read f τ z ∈ positivePairs f τ Y := by
    rw [pairs]
    exact (mem_U _).mpr ((zero_vec _).mpr (hz τ hτ))
  obtain ⟨y,hy,ey⟩ := h
  have hv : y.val f = z.val f := by
    funext i
    fin_cases i
    · exact congrArg (fun v => v.1.1) ey
    · exact congrArg (fun v => v.1.2) ey
  have e : (y-z).val = 0 := GoodPlace.zero_by_density gen _
    (fun u hu => sub_eq_zero.mpr ((key y hy u hu).trans (hz u hu).symm))
    (sub_eq_zero.mpr hv)
  rwa [← show y = z from sub_eq_zero.mp (Subtype.ext e)]

include gen hτ inert in
theorem transverse_of_pairs
    (lc : ∀ w, Primitive.LC₁ N (d0 L' w))
    (test : ∀ v ∈ positivePairs f τ Y, v.2 = 0 →
      ∃ w, ((d0 L' w f) 0,(d0 L' w f) 1) = v.1) :
    LinearMap.range (positiveMap Y) ⊓ LinearMap.ker (AllPlaces.onSubgroup L' N I) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (boundaries L' N).mkQ_surjective x
  have hz := (GoodPlace.unramified_iff inert z).mp (LinearMap.mem_ker.mp hx.2)
  obtain ⟨w,hw⟩ := test (read f τ z) ⟨z,hx.1,rfl⟩ ((zero_vec _).mpr (hz τ hτ))
  let a : cycles L' N := ⟨d0 L' w,lc w,d1_d0 _ _⟩
  have hf : a.val f = z.val f := by
    funext i
    fin_cases i
    · exact congrArg Prod.fst hw
    · exact congrArg Prod.snd hw
  have e : (a-z).val = 0 := GoodPlace.zero_by_density gen _ (by
    intro u hu
    change L' u w - w - z.val u = 0
    rw [inert u hu,hz u hu,sub_self,sub_zero]) (sub_eq_zero.mpr hf)
  exact (class_zero z).mpr ⟨w,sub_eq_zero.mp e⟩

end General

variable {p a j nS : ℕ} [Fact p.Prime]
  {J : Type*} [CommRing J] [StarRing J] [IsDomain J]
  (C : Cyclo.Data J (ZMod p) nS)
  (hN : nS = p^(a+1)) (prim : IsPrimitiveRoot C.u nS) (odd : 3 ≤ p) (hj : j ≤ a)
  {G : Type*} [Group G] {N : G → Filter G}
  {L : G →* Module.End J (Fin 2 → J)}
  {L' : G →* Module.End (ZMod p) (Fin 2 → ZMod p)}
  {I : Subgroup G} (f τ : G) (gen : GoodPlace.Generates N I f) (hτ : τ ∈ I)
  (Q : Level C.π 1 L L') (proj : ∀ x, Q.p x = C.ρ ∘ x)
  (ram : ∀ u ∈ I, ∃ b : ℕ, ∀ x, L u x = star C.u ^ (p^j*b) • x)
  (tame : ∀ x, L τ x = star C.u ^ (p^j) • x)
  {E D : Type*} [AddCommGroup E] [AddCommGroup D] [Module J D]
  {H : G →* Module.End J D} {M : G →* AddMonoid.End E}
  {W : Tower C.π L N M} {B' : Embedding H M} {P : W.Points B'}
  (Δ : P.Decomposition) (rank : Fintype.card Δ.U = 0)
  (F : (Fin 2 → J) → (Fin 2 → J)) (n : ℕ)
  (frob : ∀ x, L f x = star C.u ^ n • F x)

omit [IsDomain J] in
include proj ram in
theorem trivial_inertia : ∀ u ∈ I, ∀ x, L' u x = x := by
  intro u hu x
  obtain ⟨b,hb⟩ := ram u hu
  obtain ⟨t,rfl⟩ := Q.onto x
  rw [← Q.act,hb,proj,proj]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,twist_residue,one_mul]

omit [IsDomain J] in
include P Q in
theorem residual_continuous (w) : Primitive.LC₁ N (d0 L' w) := by
  obtain ⟨t,rfl⟩ := Q.onto w
  rw [← Q.principal_map]
  exact Q.continuous _ (P.lattice.continuous t)

include hN prim odd hj ram tame rank in
/-- For a positive representative, the selected generator detects its
entire inertia restriction. This requires no generation assumption on
the full inertia group. -/
theorem detects_inertia (z : cycles L' N)
    (hz : (boundaries L' N).mkQ z ∈ LinearMap.range (positiveMap (Δ.positive Q)))
    (hzero : z.val τ = 0) : ∀ u ∈ I, z.val u = 0 := by
  obtain ⟨d,hd,ht⟩ := inertia_difference C hN prim odd hj τ tame
  obtain ⟨x,c,hc,rfl⟩ :=
    (positive_representatives P.lattice hd ht Δ.lifts Q (rank_zero_torsion Δ rank) z).mp hz
  have he (g : G) : L g x - x = C.π^(p^j) • c.val g :=
    congrArg (fun a : Z C.π L N => a.val g) hc
  have hdx : c.val τ = d • x := by
    apply power_injective P.lattice.regular (p^j)
    change C.π^(p^j) • c.val τ = C.π^(p^j) • d • x
    rw [← he,ht,smul_comm]
  change Q.p (c.val τ) = 0 at hzero
  rw [hdx,Q.smul] at hzero
  have hx : Q.p x = 0 := (hd.map Q.ρ).smul_eq_zero.mp hzero
  intro u hu
  obtain ⟨b,hb⟩ := ram u hu
  obtain ⟨e,he',_⟩ := (Leading.value_iff C hN prim odd hj b 1 1
    (by rw [sub_self]; exact dvd_zero _) (-(b : ZMod p))).mpr (by simp)
  rw [mul_one] at he'
  have hux : c.val u = e • x := by
    apply power_injective P.lattice.regular (p^j)
    change C.π^(p^j) • c.val u = C.π^(p^j) • e • x
    rw [← he,hb,← mul_smul,he',sub_smul,one_smul]
  change Q.p (c.val u) = 0
  rw [hux,Q.smul,hx,smul_zero]

/-- The two conclusions of the local criterion, in continuous H¹. -/
def Criterion (I : Subgroup G) (Y : Positive L' N) (effective : Prop) : Prop :=
  (effective →
    LinearMap.range (positiveMap Y) ⊓ LinearMap.ker (AllPlaces.onSubgroup L' N I) = ⊥) ∧
  (¬ effective →
    LinearMap.range (positiveMap Y) = LinearMap.ker (AllPlaces.onSubgroup L' N I))

include hN prim odd hj gen hτ proj ram tame rank frob in
theorem width_two_criterion (hF : ∀ x k, (p : J) ∣ F x k - x k) :
    Criterion I (Δ.positive Q) (p^j ∣ n) := by
  have inert := trivial_inertia C Q proj ram
  have pairs : positivePairs f τ (Δ.positive Q) =
      ↑(if p^j ∣ n then WidthTwo.W ((n / p^j : ℕ) : ZMod p) else U (ZMod p)) := by
    rw [positive_pairs C hN prim odd hj f τ gen Q proj ram tame Δ rank F n frob]
    ext v
    exact width_two C hN prim odd hj F id hF
      (fun x k => by rw [id_eq,sub_self]; exact dvd_zero _) n v
  constructor
  · intro hn
    rw [ite_eq_left hn] at pairs
    apply transverse_of_pairs gen hτ inert _ (residual_continuous (P := P) C Q)
    intro v hv hzero
    rw [pairs] at hv
    have hz := (mem_W _ _).mp hv
    rw [hzero,smul_zero] at hz
    exact ⟨0,by rw [hz,d0,map_zero,sub_zero]; rfl⟩
  · intro hn
    rw [ite_eq_right hn] at pairs
    exact unramified_of_pairs gen hτ inert _
      (detects_inertia C hN prim odd hj τ Q ram tame Δ rank) pairs

variable (A : J) (hA : C.ρ A ≠ 0)
  (hF₀ : ∀ x, (p : J) ∣ F x 0 - (x 0 + A*x 1))
  (hF₁ : ∀ x, (p : J) ∣ F x 1 - x 1)

omit [IsDomain J] in
include proj frob hF₀ hF₁ in
theorem residual_jordan (w : Fin 2 → ZMod p) :
    (d0 L' w f 0,d0 L' w f 1) = (C.ρ A * w 1,0) := by
  have res {x y : J} (h : (p : J) ∣ x - y) : C.ρ x = C.ρ y := by
    obtain ⟨z,hz⟩ := h
    rw [← sub_eq_zero,← map_sub,hz,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]
  obtain ⟨t,rfl⟩ := Q.onto w
  rw [d0,← Q.act,frob,proj,proj]
  simp only [Pi.sub_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,
    twist_residue,one_mul,res (hF₀ t),res (hF₁ t),map_add,add_sub_cancel_left,sub_self]

include hN prim odd hj gen hτ proj ram tame rank frob hA hF₀ hF₁ in
theorem width_one_criterion :
    Criterion I (Δ.positive Q) (p^j ∣ n) := by
  have inert := trivial_inertia C Q proj ram
  have pairs (v) : v ∈ positivePairs f τ (Δ.positive Q) ↔
      if p^j ∣ n then v.1.2 = 0 ∧ v.2.2 = 0 else v.2 = 0 := by
    rw [positive_pairs C hN prim odd hj f τ gen Q proj ram tame Δ rank F n frob]
    exact width_one C hN prim odd hj F id A hA hF₀ hF₁
      (fun x k => by rw [id_eq,sub_self]; exact dvd_zero _) n v
  constructor
  · intro hn
    apply transverse_of_pairs gen hτ inert _ (residual_continuous (P := P) C Q)
    intro v hv _
    rw [pairs,ite_eq_left hn] at hv
    refine ⟨![0,v.1.1 / C.ρ A],?_⟩
    rw [residual_jordan C f Q proj F n frob A hF₀ hF₁]
    exact Prod.ext (mul_div_cancel₀ _ hA) hv.1.symm
  · intro hn
    apply unramified_of_pairs gen hτ inert _
      (detects_inertia C hN prim odd hj τ Q ram tame Δ rank)
    ext v
    rw [pairs,ite_eq_right hn]
    rfl

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.width_two_criterion
#print axioms ECPoints.PowerLocal.width_one_criterion
