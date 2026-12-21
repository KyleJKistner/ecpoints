import Bridge.PowerLocal
import Selmer.Inertia

/-!
# Width one for higher-order twists

The unramified class coordinate is the second Frobenius entry. The
transverse coordinate is the first inertia entry. We keep the full pair
of values throughout, including the arbitrary first Frobenius entry
coming from a residual coboundary in a Jordan basis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.PowerLocal
open Selmer Cyclo WidthTwo Leading PrimePowerSwitch

variable {p a i j N : ℕ} [Fact p.Prime]
  {J : Type*} [CommRing J] [StarRing J]
  (C : Cyclo.Data J (ZMod p) N)

/-- The two Frobenius digits and two inertia values in Jordan coordinates. -/
def Jordan (s : ℕ) (δ : J) (v : Local (ZMod p)) : Prop :=
  ∃ x y : J, Digit C s (δ*x+y) v.1.1 ∧ Digit C s (δ*y) v.1.2 ∧
    v.2.1 = -C.ρ x ∧ v.2.2 = -C.ρ y

theorem Digit.dvd {s : ℕ} {w : J} {v : ZMod p} (h : Digit C s w v) : C.π^s ∣ w := by
  obtain ⟨z,hz,_⟩ := h
  exact ⟨z,hz.symm⟩

theorem zero_of_power {s : ℕ} (hs : 0 < s) {w : J} (hw : C.π^s ∣ w) : C.ρ w = 0 :=
  (C.kernel w).mpr (dvd_trans (dvd_pow_self _ hs.ne') hw)

theorem jordan_long {s : ℕ} (hs : 0 < s) {δ : J} (hδ : C.π^s ∣ δ)
    (v : Local (ZMod p)) :
    Jordan C s δ v ↔ v.1.2 = 0 ∧ v.2.2 = 0 := by
  obtain ⟨d,rfl⟩ := hδ
  constructor
  · rintro ⟨x,y,h₀,h₁,_,hy⟩
    have hz := zero_of_power C hs ((dvd_add_right
      (dvd_mul_of_dvd_left (dvd_mul_right (C.π^s) d) x)).mp (h₀.dvd C))
    rw [mul_assoc,digit_exact,map_mul,hz,mul_zero] at h₁
    exact ⟨h₁,by rw [hy,hz,neg_zero]⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨x,hx⟩ := C.surj (-v.2.1)
    obtain ⟨z,hz⟩ := C.surj v.1.1
    let y := C.π^s * (z-d*x)
    have hy : C.ρ y = 0 := zero_of_power C hs (dvd_mul_right _ _)
    refine ⟨x,y,?_,?_,by rw [hx,neg_neg],by rw [h₂,hy,neg_zero]⟩
    · rw [show C.π^s*d*x + y = C.π^s*z by unfold y; ring,digit_exact,hz]
    · rw [mul_assoc,digit_exact,map_mul,hy,mul_zero,h₁]

variable [IsDomain J]

theorem jordan_short {s r : ℕ} (hr : 0 < r) (gap : 2*r < s) {δ d : J}
    (hδ : δ = C.π^r * d) (hd : IsUnit d) (v : Local (ZMod p)) :
    Jordan C s δ v ↔ v.2 = 0 := by
  have hs : 0 < s := by omega
  have hz : C.ρ δ = 0 := zero_of_power C hr ⟨d,hδ⟩
  constructor
  · rintro ⟨x,y,h₀,h₁,hx,hy⟩
    have hn : C.π ≠ 0 := by simpa using C.nonzero 1
    have h := (Inertia.width_one hn hδ hd s x y).mp ⟨h₀.dvd C,h₁.dvd C⟩
    have ex := zero_of_power C (show 0 < s-2*r by omega) h.2
    have ey := zero_of_power C hs h.1
    rw [map_add,map_mul,hz,zero_mul,zero_add] at ey
    exact Prod.ext (by rw [hx,ex,neg_zero]; rfl) (by rw [hy,ey,neg_zero]; rfl)
  · intro h
    obtain ⟨t,ht⟩ := C.surj v.1.1
    have hd' := (hd.map C.ρ).ne_zero
    obtain ⟨z,hz'⟩ := C.surj (v.1.2 / (-(C.ρ d)^2))
    let x := C.π^(s-2*r) * z
    let y := C.π^s*t - δ*x
    have ex : C.ρ x = 0 := zero_of_power C (show 0 < s-2*r by omega) (dvd_mul_right _ _)
    have ey : C.ρ y = 0 := by
      rw [show y = _ from rfl,map_sub,zero_of_power C hs (dvd_mul_right _ _),map_mul,hz,
        zero_mul,sub_zero]
    have e : δ^2*x = C.π^s * (d^2*z) := by
      have ep : (C.π^r)^2 * C.π^(s-2*r) = C.π^s := by
        rw [← pow_mul,mul_comm r 2,← pow_add,Nat.add_sub_of_le gap.le]
      unfold x
      rw [hδ,mul_pow,← ep]
      ring
    refine ⟨x,y,?_,?_,by rw [h,ex,neg_zero]; rfl,by rw [h,ey,neg_zero]; rfl⟩
    · rw [show δ*x+y = C.π^s*t by unfold y; ring,digit_exact,ht]
    · have eq : δ*y = C.π^s * (δ*t-d^2*z) := by
        calc
          _ = C.π^s * (δ*t) - δ^2*x := by unfold y; ring
          _ = _ := by rw [e,mul_sub]
      rw [eq,digit_exact,map_sub,map_mul,map_mul,map_pow,hz,hz',zero_mul,zero_sub,
        ← neg_mul,mul_div_cancel₀ _ (neg_ne_zero.mpr (pow_ne_zero _ hd'))]

omit [IsDomain J] in
theorem digit_mul {s : ℕ} (t : J) (ht : C.ρ t ≠ 0) (w : J) (v : ZMod p) :
    Digit C s (t*w) (C.ρ t * v) ↔ Digit C s w v := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := (C.unit t ht).dvd_mul_left.mp (h.dvd C)
    rw [mul_left_comm,digit_exact,map_mul] at h
    rw [digit_exact]
    exact mul_left_cancel₀ ht h
  · rintro ⟨z,hz,rfl⟩
    exact ⟨t*z,by rw [mul_left_comm,hz],map_mul C.ρ _ _⟩

omit [IsDomain J] in
theorem twist_residue (n : ℕ) : C.ρ (star C.u ^ n) = 1 := by
  have he := congrArg C.ρ C.unitary
  rw [map_mul,C.u_one,one_mul,map_one] at he
  rw [map_pow,he,one_pow]

variable (hN : N = p^(a+1)) (primitive : IsPrimitiveRoot C.u N) (odd : 3 ≤ p) (hj : j ≤ a)
  (F T : (Fin 2 → J) → (Fin 2 → J)) (A : J) (hA : C.ρ A ≠ 0)
  (hF₀ : ∀ x, (p : J) ∣ F x 0 - (x 0 + A*x 1))
  (hF₁ : ∀ x, (p : J) ∣ F x 1 - x 1)
  (hT : ∀ x k, (p : J) ∣ T x k - x k)

include hN primitive odd hj hF₀ hF₁ hT hA in
/-- In the upper triangular basis the shear coefficient can be any unit.
Multiplying the second coordinate by the twisted shear puts the upper
right entry of the difference matrix equal to one. -/
theorem jordan_boundary (n : ℕ) (v : Local (ZMod p)) :
    Boundary₂ C (p^j) n F T v ↔
    Jordan C (p^j) (star C.u ^ n - 1)
      ((v.1.1,C.ρ A*v.1.2),(v.2.1,C.ρ A*v.2.2)) := by
  let t := star C.u ^ n * A
  let δ := star C.u ^ n - 1
  have et : C.ρ t = C.ρ A := by rw [show t = _ from rfl,map_mul,twist_residue,one_mul]
  have nt : C.ρ t ≠ 0 := et.symm ▸ hA
  have h₀ (x) : Digit C (p^j) (star C.u ^ n * F x 0 - x 0) v.1.1 ↔
      Digit C (p^j) (δ*x 0 + t*x 1) v.1.1 := by
    apply digit_congr
    rw [show star C.u ^ n * F x 0 - x 0 - (δ*x 0 + t*x 1) =
      star C.u ^ n * (F x 0 - (x 0 + A*x 1)) by unfold t δ; ring]
    exact dvd_mul_of_dvd_right (precision_dvd C hN primitive odd hj (hF₀ x)) _
  have h₁ (x) : Digit C (p^j) (star C.u ^ n * F x 1 - x 1) v.1.2 ↔
      Digit C (p^j) (δ*(t*x 1)) (C.ρ A * v.1.2) := by
    rw [digit_scalar C hN primitive odd hj _ _ _ (hF₁ x),mul_left_comm δ t,
      ← et,digit_mul C t nt]
  have ht (x) (k) (u) := value_iff C hN primitive odd hj 1 _ _ (hT x k) u
  simp only [Boundary₂,h₀,h₁,ht,Nat.cast_one,neg_one_mul,Jordan]
  constructor
  · rintro ⟨x,hx,hy,hz,hw⟩
    exact ⟨x 0,t*x 1,hx,hy,hz,by rw [map_mul,et,hw,mul_neg]⟩
  · rintro ⟨x,y,hx,hy,hz,hw⟩
    obtain ⟨z,rfl⟩ := (show t ∣ y from (C.unit t nt).dvd)
    refine ⟨![x,z],hx,hy,hz,?_⟩
    rw [map_mul,et,← mul_neg] at hw
    exact mul_left_cancel₀ hA hw

include hN primitive odd hj in
theorem jordan_label (n : ℕ) (v : Local (ZMod p)) :
    Jordan C (p^j) (star C.u ^ n - 1) v ↔
      if p^j ∣ n then v.1.2 = 0 ∧ v.2.2 = 0 else v.2 = 0 := by
  have hp := Fact.out (p := p.Prime)
  split
  · rename_i hn
    obtain ⟨b,rfl⟩ := hn
    apply jordan_long C (pow_pos hp.pos _)
    obtain ⟨d,hd,_⟩ := (value_iff C hN primitive odd hj b 1 1
      (by rw [sub_self]; exact dvd_zero _) (-(b : ZMod p))).mpr (by simp)
    rw [mul_one] at hd
    exact ⟨d,hd.symm⟩
  · rename_i hn
    obtain ⟨i,b,hi,hb,rfl⟩ := lower_label hn
    obtain ⟨d,hd,_,hu⟩ := leading_unit C hN primitive odd (hi.le.trans hj) b hb
    have gap : 2*p^i < p^j := calc
      _ < p*p^i := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos i)
      _ = p^(i+1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos hi
    exact jordan_short C (pow_pos hp.pos _) gap hd hu v

include hN primitive odd hj hF₀ hF₁ hT hA in
theorem width_one (n : ℕ) (v : Local (ZMod p)) :
    Boundary₂ C (p^j) n F T v ↔
      if p^j ∣ n then v.1.2 = 0 ∧ v.2.2 = 0 else v.2 = 0 := by
  rw [jordan_boundary C hN primitive odd hj F T A hA hF₀ hF₁ hT,jordan_label C hN primitive odd hj]
  simp [Prod.ext_iff,hA]

open OAI.NumberTheory.RankCircuits.XL North Gal
open scoped Matrix
section Elliptic
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (q : Nat.Primes)
  {m : ℕ} (M : Coef.Model q.val m)
  (d r : ℕ) (g τ : GQ) (b : ZMod q)
  (hg : (Tate.rep E q).bar.rho g = !![1,b;0,1])
  (hb : b ≠ 0) (hτ : (Tate.rep E q).bar.rho τ = 1)
  (hq : 3 ≤ q.val) (hr : r ≤ d)

include hg in
theorem residual_shear (x : Fin 2 → M.A) (k : Fin 2) :
    (q.val : M.A) ∣ transport E q M g x k - ![x 0 + b.val*x 1,x 1] k := by
  let f := coefficient (Tate.data E q) M.C M.complete
  let A := (Tate.rep E q).rho g
  let B : Matrix (Fin 2) (Fin 2) ℤ_[q] := !![1,(b.val : ℤ_[q]);0,1]
  have hB : PadicInt.toZMod.mapMatrix B = !![1,b;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,RingHom.mapMatrix_apply]
  have ha : PadicInt.toZMod.mapMatrix (A - B) = 0 := by
    rw [map_sub,hB,sub_eq_zero]
    exact hg
  have hv : f.mapMatrix B *ᵥ x = ![x 0 + b.val*x 1,x 1] := by
    ext i
    fin_cases i <;> simp [B,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two,
      RingHom.mapMatrix_apply,-ZMod.natCast_val]
  have he : f.mapMatrix (A - B) *ᵥ x =
      transport E q M g x - ![x 0 + b.val*x 1,x 1] := by
    rw [map_sub,Matrix.sub_mulVec,hv]
    rfl
  change (q.val : M.A) ∣ (transport E q M g x - ![x 0 + b.val*x 1,x 1]) k
  rw [← he,Matrix.mulVec_apply,dotProduct]
  apply Finset.dvd_sum
  intro l _
  apply dvd_mul_of_dvd_left
  have hd : (q.val : ℤ_[q]) ∣ (A - B) k l :=
    (Bridge.residue q.val _).mp (congrFun (congrFun ha k) l)
  have hd' := map_dvd f hd
  rw [map_natCast] at hd'
  exact hd'

include hq hr hg hb hτ in
/-- All four entries of the evaluated connecting image. In the effective
case both second entries vanish. In the other case inertia vanishes. -/
theorem width_one_image (n : ℕ) :
    image₂ E q d r g τ n =
      if q.val^r ∣ n then {v | v.1.2 = 0 ∧ v.2.2 = 0} else ↑(U (ZMod q)) := by
  let D := Coef.standard q.val d
  have hA : D.C.ρ (b.val : D.A) ≠ 0 := by rw [map_natCast,ZMod.natCast_zmod_val]; exact hb
  have h (v) := width_one D.C rfl D.primitive hq hr
    (transport E q D g) (transport E q D τ) (b.val : D.A) hA
    (fun x => residual_shear E q D g b hg x 0)
    (fun x => residual_shear E q D g b hg x 1) (residual E q D τ hτ) n v
  ext v
  specialize h v
  split <;> rename_i hn
  · rw [ite_eq_left hn] at h
    exact h
  · rw [ite_eq_right hn] at h
    exact h

/-- Residual class coordinates in the Jordan basis. The first Frobenius
coordinate is a coboundary, and the second inertia coordinate is zero. -/
def image₁ (n : ℕ) : Set (ZMod q × ZMod q) :=
  (fun v => (v.1.2,v.2.1)) '' image₂ E q d r g τ n

include hq hr hg hb hτ in
theorem width_one_classes (n : ℕ) :
    image₁ E q d r g τ n =
      if q.val^r ∣ n then {u | u.1 = 0} else {u | u.2 = 0} := by
  rw [image₁,width_one_image E q d r g τ b hg hb hτ hq hr]
  ext u
  split
  · constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv.1
    · intro hu
      exact ⟨((0,u.1),(u.2,0)),⟨hu,rfl⟩,rfl⟩
  · constructor
    · rintro ⟨v,hv,rfl⟩
      exact congrArg Prod.fst ((mem_U _).mp hv)
    · intro hu
      exact ⟨((0,u.1),(u.2,0)),(mem_U _).mpr (Prod.ext hu rfl),rfl⟩

end Elliptic
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.width_one_image
#print axioms ECPoints.PowerLocal.width_one_classes
