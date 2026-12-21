import Bridge.PowerLocalClasses

/-!
# The criterion without a choice of Jordan basis

For B = F - 1, use B² = 0 at precision s+1. Multiplying the two
operators δ ± tB gives δ² - t²B². In the short case this supplies
denominators for every prescribed Frobenius value. In the long case
it puts an unramified Frobenius value in ker B, which is im B when
the residual endomorphism is nonzero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal
open Selmer Cyclo WidthTwo KummerControl KummerPreimage FibreSubgroup Bar

section Algebra
variable {J T : Type*} [CommRing J] [AddCommGroup T] [Module J T]
  (B : Module.End J T) {π t δ d : J} {s r : ℕ}
  (nil : ∀ x, ∃ y, B (B x) = π^(s+1) • y)
  (reg : Function.Injective (fun x : T => π • x))

def shift (δ t : J) : Module.End J T := δ • LinearMap.id + t • B

theorem shift_apply (δ t : J) (x : T) :
    shift B δ t x = δ • x + t • B x := rfl

theorem shift_cancel (δ t : J) (x : T) :
    shift B δ (-t) (shift B δ t x) = δ^2 • x - t^2 • B (B x) := by
  rw [shift_apply,shift_apply,map_add,map_smul,map_smul,neg_smul,smul_add,smul_add,
    smul_comm δ t,← mul_smul δ δ,← mul_smul t t,sq,sq]
  abel

include nil reg in
theorem short_zero (gap : 2*r < s) (hδ : δ = π^r*d) (hd : IsUnit d)
    {x z : T} (h : shift B δ t x = π^s • z) : ∃ y, x = π • y := by
  obtain ⟨y,hy⟩ := nil x
  have e := shift_cancel B δ t x
  rw [h,map_smul,hy,pow_succ π s,mul_smul (π^s) π,smul_comm (t^2) (π^s)] at e
  have he := (eq_sub_iff_add_eq.mp e).symm
  rw [← smul_add,hδ,mul_pow,← pow_mul,mul_comm r 2,mul_smul] at he
  let w := shift B δ (-t) z + t^2 • π • y
  have ep : π^s = π^(2*r) * π^(s-2*r) := by rw [← pow_add,Nat.add_sub_of_le gap.le]
  have ha : d^2 • x = π^(s-2*r) • w := by
    apply power_injective reg (2*r)
    change π^(2*r) • d^2 • x = π^(2*r) • π^(s-2*r) • w
    rw [← mul_smul (π^(2*r)) (π^(s-2*r)),← ep]
    unfold w
    rw [hδ]
    exact he
  obtain ⟨b,hb⟩ := (hd.pow 2).exists_left_inv
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s-2*r ≠ 0 by omega)
  rw [Nat.succ_eq_add_one] at hk
  refine ⟨b • π^k • w,?_⟩
  rw [smul_comm π b,← mul_smul π (π^k),← pow_succ',← hk,← ha,← mul_smul,hb,one_smul]

include nil in
theorem short_lift (gap : 2*r < s) (hδ : δ = π^r*d) (hd : IsUnit d)
    (t : J) (w : T) :
    ∃ x z : T, shift B δ t x = π^s • z ∧ (∃ y, z = w - π • y) ∧ (∃ y, x = π • y) := by
  obtain ⟨y,hy⟩ := nil w
  obtain ⟨b,hb⟩ := (hd.pow 2).exists_left_inv
  let a := π^(s-2*r) * b
  let x := a • shift B δ (-t) w
  have ha : a * δ^2 = π^s := by
    unfold a
    rw [hδ,mul_pow,← pow_mul,mul_comm r 2,mul_mul_mul_comm,hb,mul_one,← pow_add,
      Nat.sub_add_cancel gap.le]
  refine ⟨x,w - π • ((a*t^2) • y),?_,⟨_,rfl⟩,?_⟩
  · have e := shift_cancel B δ (-t) w
    rw [neg_neg,neg_sq,hy] at e
    unfold x
    rw [map_smul,e,smul_sub,← mul_smul,ha,← mul_smul a,smul_comm (a*t^2),
      pow_succ π s,mul_smul (π^s) π,smul_sub]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s-2*r ≠ 0 by omega)
    unfold x a
    rw [mul_smul,hk,pow_succ',mul_smul]
    exact ⟨_,rfl⟩

include nil reg in
theorem long_kernel (hδ : π^s ∣ δ) {x z : T}
    (h : shift B δ t x = π^s • z) (hx : ∃ y, x = π • y) : ∃ w, B z = π • w := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨d,rfl⟩ := hδ
  obtain ⟨w,hw⟩ := nil (π • y)
  have e := congrArg B h
  rw [shift_apply,map_add,map_smul B t,hw,map_smul,map_smul,map_smul,
    mul_smul,pow_succ π s,mul_smul (π^s) π,smul_comm t (π^s),← smul_add] at e
  refine ⟨d • B y + t • w,?_⟩
  rw [smul_add,smul_comm π d,smul_comm π t]
  exact power_injective reg s e.symm

end Algebra

theorem range_eq_kernel {k : Type*} [Field k] (B : Module.End k (Fin 2 → k))
    (nz : B ≠ 0) (nil : ∀ x, B (B x) = 0) :
    LinearMap.range B = LinearMap.ker B := by
  have le : LinearMap.range B ≤ LinearMap.ker B := by
    rintro _ ⟨x,rfl⟩
    exact nil x
  apply Submodule.eq_of_le_of_finrank_eq le
  have rank := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_pi,Fintype.card_fin] at rank
  have low : Module.finrank k (LinearMap.range B) ≠ 0 := by
    rw [Ne,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
    exact nz
  have high := Submodule.finrank_mono le
  omega

variable {p a i j nS : ℕ} [Fact p.Prime] {J : Type*} [CommRing J] [StarRing J]
  (C : Cyclo.Data J (ZMod p) nS)

def coord (x : Fin 2 → J) := (C.ρ (x 0),C.ρ (x 1))

theorem coord_zero (x : Fin 2 → J) : coord C x = 0 ↔ ∃ y, x = C.π • y := by
  refine (zero_vec (C.ρ ∘ x)).trans ?_
  constructor
  · intro h
    choose y hy using fun k => (C.kernel (x k)).mp (congrFun h k)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    funext k
    exact (C.kernel _).mpr (dvd_mul_right _ _)

theorem coord_onto : Function.Surjective (coord C) := by
  intro v
  obtain ⟨x,hx⟩ := C.surj v.1
  obtain ⟨y,hy⟩ := C.surj v.2
  exact ⟨![x,y],Prod.ext hx hy⟩

theorem coord_sub_pi (x y : Fin 2 → J) : coord C (x - C.π • y) = coord C x := by
  simp [coord,C.pi_zero]

theorem coord_reg : Function.Injective (fun x : Fin 2 → J => C.π • x) := by
  intro x y h
  exact funext fun k => C.uniformizer.regular (congrFun h k)

variable [IsDomain J]
  (hN : nS = p^(a+1)) (prim : IsPrimitiveRoot C.u nS) (odd : 3 ≤ p) (hj : j ≤ a)
  (B : Module.End J (Fin 2 → J)) (n : ℕ)
  (nil : ∀ x, ∃ y, B (B x) = C.π^(p^j+1) • y)

include hN prim odd hj in
theorem boundary_vector (v : Local (ZMod p)) :
    Boundary₂ C (p^j) n (fun x => B x + x) id v ↔
      ∃ x z, shift B (star C.u ^ n - 1) (star C.u ^ n) x = C.π^(p^j) • z ∧
        coord C z = v.1 ∧ -coord C x = v.2 := by
  have h (x : Fin 2 → J) :
      shift B (star C.u ^ n - 1) (star C.u ^ n) x =
        star C.u ^ n • (B x+x) - x := by
    rw [shift_apply,sub_smul,one_smul,smul_add]
    abel
  have ht (x : J) (z) := Leading.value_iff C hN prim odd hj 1 x x
    (by rw [sub_self]; exact dvd_zero _) z
  unfold Boundary₂
  apply exists_congr
  intro x
  conv_rhs =>
    arg 1
    ext z
    rw [← and_assoc]
  rw [← and_assoc,exists_and_right]
  change _ ↔ (∃ z, shift B (star C.u ^ n - 1) (star C.u ^ n) x = C.π^(p^j) • z ∧
    coord C z = v.1) ∧ -coord C x = v.2
  unfold coord
  rw [h,← digits_iff C]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,id_eq,ht,Nat.cast_one,neg_one_mul,
    Prod.ext_iff,Prod.fst_neg,Prod.snd_neg]
  exact and_congr Iff.rfl (and_congr eq_comm eq_comm)

include hN prim odd hj nil in
theorem short_plane (hn : ¬ p^j ∣ n) (v : Local (ZMod p)) :
    Boundary₂ C (p^j) n (fun x => B x + x) id v ↔ v.2 = 0 := by
  rw [boundary_vector C hN prim odd hj]
  obtain ⟨i,b,hi,hb,rfl⟩ := lower_label hn
  obtain ⟨d,hd,_,hu⟩ := leading_unit C hN prim odd (hi.le.trans hj) b hb
  have hp := Fact.out (p := p.Prime)
  have gap : 2*p^i < p^j := calc
    _ < p*p^i := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos i)
    _ = p^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hp.pos hi
  constructor
  · rintro ⟨x,z,h,_,hx⟩
    rw [← hx,neg_eq_zero,coord_zero]
    exact short_zero B nil (coord_reg C) gap hd hu h
  · intro h
    obtain ⟨w,hw⟩ := coord_onto C v.1
    obtain ⟨x,z,hx,⟨y,rfl⟩,hy⟩ :=
      short_lift B nil gap hd hu (star C.u ^ (p^i*b)) w
    exact ⟨x,_,hx,(coord_sub_pi C w y).trans hw,by rw [h,neg_eq_zero,coord_zero]; exact hy⟩

include hN prim odd hj nil in
theorem long_image (hn : p^j ∣ n) (v : Local (ZMod p))
    (hv : Boundary₂ C (p^j) n (fun x => B x+x) id v) (hz : v.2 = 0) :
    ∃ z, coord C z = v.1 ∧ coord C (B z) = 0 := by
  obtain ⟨x,z,h,he,hx⟩ := (boundary_vector C hN prim odd hj B n v).mp hv
  rw [hz,neg_eq_zero,coord_zero] at hx
  obtain ⟨b,rfl⟩ := hn
  obtain ⟨d,hd,_⟩ := (Leading.value_iff C hN prim odd hj b 1 1
    (by rw [sub_self]; exact dvd_zero _) (-(b : ZMod p))).mpr (by simp)
  rw [mul_one] at hd
  exact ⟨z,he,(coord_zero C _).mpr (long_kernel B nil (coord_reg C) ⟨d,hd.symm⟩ h hx)⟩

variable {G : Type*} [Group G] {N : G → Filter G}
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
  (frob : ∀ x, L f x = star C.u ^ n • (B x+x))

omit [IsDomain J] in
include proj frob in
theorem reduce_difference (x : Fin 2 → J) :
    (L' f - 1) (Q.p x) = Q.p (B x) := by
  change L' f (Q.p x) - Q.p x = _
  rw [← Q.act,frob,proj,proj,proj]
  funext k
  simp only [Pi.sub_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,
    twist_residue,one_mul,Pi.add_apply,map_add,add_sub_cancel_right]

include hN prim odd hj nil gen hτ proj ram tame rank frob in
theorem nilpotent_criterion (nz : L' f ≠ 1) :
    Criterion I (Δ.positive Q) (p^j ∣ n) := by
  have inert := trivial_inertia C Q proj ram
  have pairs := positive_pairs C hN prim odd hj f τ gen Q proj ram tame Δ rank
    (fun x => B x+x) n frob
  constructor
  · intro hn
    have hB := reduce_difference C B n f Q proj frob
    have nil' (w) : (L' f - 1) ((L' f - 1) w) = 0 := by
      obtain ⟨x,rfl⟩ := Q.onto w
      obtain ⟨y,hy⟩ := nil x
      rw [hB,hB,hy,pow_succ',mul_smul]
      exact (Q.kernel _).mpr ⟨_,by rw [pow_one]⟩
    have eq := range_eq_kernel (L' f - 1) (sub_ne_zero.mpr nz) nil'
    apply transverse_of_pairs gen hτ inert _ (residual_continuous (P := P) C Q)
    intro v hv hz
    rw [pairs] at hv
    obtain ⟨z,he,hz'⟩ := long_image C hN prim odd hj B n nil hn v hv hz
    have hr : Q.p z ∈ LinearMap.range (L' f - 1) := by
      rw [eq,LinearMap.mem_ker,hB,proj]
      exact (zero_vec _).mp hz'
    obtain ⟨w,hw⟩ := hr
    refine ⟨w,?_⟩
    change d0 L' w f = Q.p z at hw
    rw [hw,proj]
    exact he
  · intro hn
    apply unramified_of_pairs gen hτ inert _
      (detects_inertia C hN prim odd hj τ Q ram tame Δ rank)
    rw [pairs]
    ext v
    exact short_plane C hN prim odd hj B n nil hn v

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.nilpotent_criterion
