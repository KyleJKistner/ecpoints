import Bridge.ProcyclicTiltFourierScale

/-!
# The actual marked Frobenius witnesses nonvanishing at its recorded vector
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open Filter Finset
open scoped Topology Classical



open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 190000

open ECPoints.Curve.Record (Cycle BaseGal level)
open ECPoints.Curve.Record.Kummer (pair labels)
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
variable {G : Type} [CommGroup G] [Fintype G] (p : Nat.Primes)
    (d j n : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    {C : Subgroup G} (T : PrimeSet)
    (ι : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1))
    (inj : Function.Injective ι)
    (H : InertiaType π C n j) (hj : j ≤ n)
local notation "V" => Reading p (j+1) T
local notation "U" => Reading p (d+1) T

local notation "W" => Sampling.Cyclic p (n+1)
local notation "N" => p.val ^ (n+1)
local notation "D" => push p d j T ι

variable (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (test : Bool) (ψ : Frequency (Reading p (d+1) T))
local notation "h₀" => Nat.succ_le_succ hj
local notation "D₀" => Data E p n ξ (j+1) (h₀) T z
local notation "R₀" => reads E p n ξ (j+1) (h₀) T z
local notation "V₀" => Modes.reading E p d n (j+1) T ξ z (h₀)
local notation "C₀" => Modes.checked E p d n (j+1) T ξ z (h₀) test
local notation "k₁" => Fourier.kernel p d j T ι ψ
local notation "M₀" => mark p d j n T ι
local notation "B₀" => ((Nat.card (D₀) : ℝ) * (Nat.card (ZMod (p.val ^ (n+1)))ˣ : ℝ))

local notation "J₀" => Joint E p n (j+1) (h₀) T
local notation "Z₀" => allZero E p n ξ (j+1) (h₀) T z
local notation "Y₁" => modelPairs E p d j n T hj ξ z test
local notation "f₁" => modelLabel E p d j n T ι hj ξ z
local notation "A₁" => scale E p d j n T hj ξ z
variable (v : Reading p (d+1) T) (a : Sampling.Cyclic p (n+1))

variable {q : Nat.Primes} (split : p.val ^ (n+1) ∣ q.val-1) (hne : q ≠ p) (away : q ∉ T)
def atSplit {q : Nat.Primes} (h : p.val ^ (n+1) ∣ q.val-1) (ne : q ≠ p) :
    (level p n).ker :=
  ⟨Harmonic.Frob q,MonoidHom.mem_ker.mpr ((level_frob p n ne).mpr h)⟩

local notation "g₁" => atSplit p n split hne

theorem count_pos {A L : Type*} [CommGroup L] (s : Finset A) (f : A → L)
    (w : L) (x : A) (hx : x ∈ s) (e : f x = w) : 1 ≤ Fourier.count s f w := by
  unfold Fourier.count
  rw [Nat.one_le_cast]
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩⟩

include away in
theorem read_prime :
    (V₀) ((R₀) (g₁)) = canonical p j T ((pow_dvd_pow _ (h₀)).trans split) := by
  funext i
  apply Multiplicative.toAdd.injective
  apply root_injective (North.primitive_zeta (NeZero.ne (p.val ^ (j+1))))
  change North.zeta _ ^
    (decode p (j+1) T (labels p n (j+1) (h₀) T (toBase p n (g₁))) i).toAdd.val =
      North.zeta _ ^ (character ((pow_dvd_pow _ (h₀)).trans split)
        (ECPoints.Global.NorthBridge.Frob i.val)).toAdd.val
  rw [decode_eq,Record.Kummer.labels_apply]
  have hr := Record.Mode.root_pow p (j+1) i.val
  have hne' : i.val ≠ q := fun e => away (e ▸ i.property)
  exact congrArg (fun a => a / Record.Mode.root p (j+1) i.val)
    (root_frob ((pow_dvd_pow _ (h₀)).trans split) hr hne') |>.trans
      (mul_div_cancel_right₀ _ (nonzero hr))

include inj H split hne away in
theorem at_least_one (g : Generator C) (eq : tameReading p d π T (q,g.val) = v)
    (hw : MarkedData.width E p q = 1) :
    1 ≤ Fourier.count (modelPairs E p d j n T hj ξ z false) (f₁) v := by
  obtain ⟨a,ha,read⟩ := attained p d j n π T ι inj H hj split g
  refine count_pos _ _ _ ((R₀) (g₁),a) ?_ ?_
  · rw [modelPairs,Finset.mem_product,mem_model,Modes.checked_read]
    exact ⟨⟨hw,by intro he; cases he⟩,ha⟩
  change (M₀) a ((V₀) ((R₀) (g₁))) = v
  rw [read_prime E p d j n T hj ξ z split hne away]
  exact read.trans eq

include inj H split hne away in
theorem mass_lower {b : ℕ} (hb : p.val ^ (n+1) ≤ b) (hd : j ≤ d) (hm : m ≤ 2)
    (exact' : Trial.Exact E p d n (j+1) (h₀) T ξ z)
    (g : Generator C) (eq : tameReading p d π T (q,g.val) = v) (hw : MarkedData.width E p q = 1) :
    1 ≤ size p d b * (p.val:ℝ)^((d+1)*T.card) *
      predicted E p d j n T ι hj ξ z false v := by
  have hi := at_least_one E p d j n π T ι inj H hj ξ z v split hne away g eq hw
  have hd₁ := scale_bound E p d j n T hj ξ z hb hd hm exact'
  have hs := scale_pos E p d j n T hj ξ z
  rw [predicted]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd₁
    (div_nonneg (zero_le_one.trans hi) hs.le))
  rwa [mul_div_cancel₀ _ hs.ne']

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.read_prime
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.at_least_one

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.count_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.mass_lower
