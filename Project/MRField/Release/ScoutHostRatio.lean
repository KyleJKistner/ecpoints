import MRField.Release.ScoutHostPoint

/-!
# From the actual change of character to a signed inertia test

The top characters need agree on local units only. The exponent is
an integer, so a single calculation deals with both signs.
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

variable (ι : qbar →+* Qpbar ℓ)
    {a y : GK K →* Multiplicative (ZMod p)} {la : LC₁ (𝓝) a} {ly : LC₁ (𝓝) y}
    {δ : Hecke K} {ε : ℤ}

omit [NeZero n] in
theorem signed_inertia
    (ma : Match (galCharacter a la) (δ^(n/p)))
    (my : Match (galCharacter y ly) (ψ^(n/p)))
    (he : Ray.reading (finPlace K ι) δ = Ray.reading (finPlace K ι) ψ ^ ε)
    (g : localGal K ι) (hg : g.val ∈ Arith.Local.inertia ℓ) :
    (a (resK K ι g)).toAdd = (ε : ZMod p)*(y (resK K ι g)).toAdd := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have matchRatio : Match (galCharacter a la / (galCharacter y ly)^ε)
      (δ^(n/p) / (ψ^(n/p))^ε) := by
    apply (match_iff ..).mpr
    change heckeHom _ = _
    rw [map_div,map_zpow,heckeHom_apply,heckeHom_apply,(match_iff ..).mp ma,(match_iff ..).mp my]
  have unr : (δ^(n/p) / (ψ^(n/p))^ε).Unramified (finPlace K ι) := by
    apply of_not_not
    rw [← Cond.mem_ram,← Ray.silent,map_div,map_zpow,map_pow,map_pow,he,div_eq_one]
    simpa only [zpow_natCast] using
      zpow_comm (Ray.reading (finPlace K ι) ψ) ε ((n/p : ℕ) : ℤ)
  have eq := (matchRatio.unramified_iff ι).mp unr g hg
  rw [CFT.Char.div_apply,div_eq_one_iff_eq (CFT.Char.ne_zero _ _),CFT.Char.zpow_apply,
    galCharacter_apply,galCharacter_apply] at eq
  apply injective_tateChar p
  rw [← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow]
  exact eq

end MRScout.Orientation
#print axioms MRScout.Orientation.signed_inertia

