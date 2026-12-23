import MRField.Release.ScoutMatch

/-!
# The residue marking computes arithmetic Frobenius directly

The reference element of localGal is a geometric Frobenius. Its inverse
is used both here and by localDegreeMod.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5700
namespace MRScout.Mark
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι

theorem read (hn : ¬ℓ ∣ p) (a : Kˣ) (ha : ‖ι (inclQbar K a)‖ = 1)
    {t : G} (ht : IsGeoFrob t.val R) (s : ZMod p) {j : ℕ} (hj : p*j+1 = R)
    (hs : ‖ι (inclQbar K a) ^ j - ι (tateChar p s)‖ < 1) :
    ECPoints.Global.Kummer.cocycle p a (π t⁻¹) = s := by
  let x := ι (Arith.CFT.Kummer.root p a)
  have hx : x^p = ι (inclQbar K a) := by
    unfold x
    rw [← map_pow,Arith.CFT.Kummer.root_pow]
  have h1 : ‖x‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg x) (NeZero.ne p)).mp (by rw [← norm_pow,hx,ha])
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h1];exact one_ne_zero)
  have e := ht (t.val⁻¹ x) (by rw [norm_gqp_apply,h1])
  rw [show t.val (t.val⁻¹ x) = x from t.val.apply_symm_apply x,← hj,pow_succ,pow_mul,hx] at e
  apply injective_tateChar p
  apply ι.injective
  apply eq_of_pow_eq_one hn (by rw [← map_pow,tateChar_pow,map_one])
    (by rw [← map_pow,tateChar_pow,map_one])
  rw [ECPoints.Global.Kummer.char_local,← mul_one ‖_ - _‖,← h1,← norm_mul,sub_mul]
  change ‖t.val⁻¹ x / x * x - ι (tateChar p s) * x‖ < ‖x‖
  rw [h1,div_mul_cancel₀ _ h0,← dist_eq_norm]
  apply (IsUltrametricDist.dist_triangle_max _ (ι (inclQbar K a)^j * x) _).trans_lt
  rw [dist_comm,dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,h1,mul_one]
  exact max_lt e hs

theorem power_residue {x y : Q} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ‖x-y‖ < 1)
    (n : ℕ) : ‖x^n - y^n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← dist_eq_norm]
    apply (IsUltrametricDist.dist_triangle_max _ (y^n*x) _).trans_lt
    rw [dist_eq_norm,dist_eq_norm,← sub_mul,← mul_sub,norm_mul,norm_mul,hx,norm_pow,hy,
      one_pow,mul_one,one_mul]
    exact max_lt ih he

theorem lower {n j : ℕ} [NeZero n] (hp : p ∣ n) (a : Kˣ) (ha : ‖ι (inclQbar K a)‖ = 1)
    (s : ZMod n) (hs : ‖ι (inclQbar K a)^j - ι (tateChar n s)‖ < 1) :
    ‖ι (inclQbar K a)^(j*(n/p)) - ι (tateChar p s.cast)‖ < 1 := by
  have h := power_residue (by rw [norm_pow,ha,one_pow])
    (norm_one_of_pow_one (by rw [← map_pow,tateChar_pow,map_one]) (NeZero.ne n)) hs (n/p)
  rw [← map_pow ι (tateChar n s),tateChar_pow_div hp,← pow_mul] at h
  exact h

end MRScout.Mark
#print axioms MRScout.Mark.read
#print axioms MRScout.Mark.lower

