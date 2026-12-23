import MRField.Release.ScoutHostRatio

/-!
# From the sampler's actual row to the exceptional cup

The local coordinate may be a restriction of a cochain on the joint
group. The change of character is read from the top Hecke quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace MRScout.Orientation
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter Topology Function
open scoped Classical
open MRScout.Orient
open MRField.Auxiliary Local Place Finset IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {n : ℕ} [NeZero n] {r : Nat.Primes} {h : K ≤ L}
  {p : ℕ} [Fact p.Prime]
  {v : FinPlace K} {A : Type} {s : Setup h n} {c : Atom K n → A}
  {U X : ℝ} {i j : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}
  {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {ρ : GK L →* G}

open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.Procyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Multiplicative
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {hd : n ∣ N} {z : G} {ψ : Hecke K}
    (S : Selection s ρ hd p v ψ z ℓ)
local notation "H" => localGal K (Selection.point S)
local notation "π" => resK K (Selection.point S)
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K (Selection.point S))
local notation "Q" => MonoidHom.comp ρ (upstairs K (Selection.point S) (Selection.full S))

namespace Selection
open ECPoints.Global.LocalCyclic
variable {a : GK K →* Multiplicative (ZMod p)} {la : LC₁ (𝓝) a}
    {δ : Hecke K} {ε : ℤ} (f : G → ZMod p)
    (hq : IsLocallyConstant ρ)
include hq

omit [Fintype G] in
theorem cup (ma : Match (galCharacter a la) (δ^(n/p)))
    (he : Ray.reading v δ = Ray.reading v ψ ^ ε)
    (hi : OnInertia Q f) (ha : OnPowers f (ρ S.τ)) :
    ∃ w : cycles χ (𝓝),
      (∀ g h : H, w.val g h = (a (π g)).toAdd * (tateLine K p (π g) * f (Q h))) ∧
      Mark.Reads S.point S.signed.data w (ε : ZMod p) (f z) := by
  have lq := upstairs_lc (K := K) S.full ρ ((IsLocallyConstant.iff_eventually_eq _).mp hq)
  have proj : Q S.lift = ρ S.τ := by rw [MonoidHom.comp_apply,S.above]
  obtain ⟨lf,cf,if₀⟩ := restricted S.single S.geo lq hi (by rw [proj]; exact ha)
  let u := fun g : H => (a (π g)).toAdd
  have cu (g h : H) : u (g*h) = u g + u h := by
    dsimp only [u]
    rw [map_mul,map_mul,toAdd_mul]
  have lu : LC₁ (𝓝) u :=
    fun g => (local_lc S.point a la g).mono fun _ e => congrArg toAdd e
  let w := Mark.test S.point u (f ∘ Q) lu lf cu cf
  have hw (g h : H) : w.val g h = u g * (tateLine K p (π g) * f (Q h)) := rfl
  refine ⟨w,hw,?_⟩
  obtain ⟨y,ly,my⟩ := Marking.raw (s := S.single)
  have hu' : Ray.reading (finPlace K S.point) δ =
      Ray.reading (finPlace K S.point) S.single.factor ^ ε := by
    rw [S.place,S.agree,he]
  have val := S.signed.sampled my (show Orient.Probe y w (ε : ZMod p) Q f (ρ S.τ) from
    ⟨u,S.lift,cu,signed_inertia S.point ma my hu',lf,cf,if₀,S.geo,proj,hw⟩)
  rw [S.rotated] at val
  exact val

omit [Fintype G] in
theorem term (ma : Match (galCharacter a la) (δ^(n/p)))
    (he : Ray.reading v δ = Ray.reading v ψ ^ ε)
    (hi : OnInertia Q f) (ha : OnPowers f (ρ S.τ))
    {Z : GK K → GK K → qbarˣ}
    (cmp : UnitLocal.compares S.point Z
      (fun g h => (a (π g)).toAdd * (tateLine K p (π g) * f (Q h)))) :
    AnyPlace.term S.point Z (ε : ZMod p) (f z) := by
  obtain ⟨w,hw,hr⟩ := S.cup f hq ma he hi ha
  refine ⟨S.signed.data,w,?_,hr⟩
  rw [show w.val = _ from funext (fun g => funext (hw g))]
  exact cmp

end Selection
end MRScout.Orientation
#print axioms MRScout.Orientation.Selection.cup
#print axioms MRScout.Orientation.Selection.term

