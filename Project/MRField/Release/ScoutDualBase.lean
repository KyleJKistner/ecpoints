import MRField.Release.ScoutTransport

/-!
# Restriction of the dual cup
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7100
namespace MRScout.DualBase
open MRScout.Tower MRScout.Reduction
open MRField Orbit MRScout.Normal MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open scoped Classical
variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] [Algebra E ℂ] [IsScalarTower k E ℂ]
    (A : SAV.AbVar k) {L : (group A).alg.X.Line}
    (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) (u : AlgebraicClosure E →ₐ[E] ℂ)
    (f : SAV.Lift k K E)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Q" => A.Point (AlgebraicClosure E)
local notation "U" => (AlgebraicClosure K)ˣ
variable {p a : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p a)
  (ψ : SAV.GK E →* Indices p a) (hc : IsLocallyConstant φ) (hd : IsLocallyConstant ψ) (r : ℕ)
local notation "V" => Points p a P
local notation "W" => Points p a Q
local notation "D" => delta p a P
local notation "F" => delta p a Q
local notation "N" => p^(r+1)
local notation "ι" => Change.embed A p a f
local notation "J" => Balanced.form A T j φ hc
local notation "I" => Balanced.form A T u ψ hd
variable (c : ℕ) (h : ∀ z, u (f.top z) = j z)

theorem compatibility (h : ∀ z, u (f.top z) = j z) (b : Bounded J c) (b' : Bounded I c)
    (x : V) (y : Target J c) (hx : (D ^ r) x = 0) (hy : (parameter J c ^ r) y = 0) :
    Base.push f (Descend.value (quotient J c b) r x y).toMul =
      (Descend.value (quotient I c b') r (ι x)
        (Transport.map A T j u f φ ψ hc hd c h y)).toMul := by
  let g := quotient J c b
  let g' := quotient I c b'
  let i := Transport.map A T j u f φ ψ hc hd c h
  obtain ⟨v,rfl⟩ := level.surj D c (J).onto x
  obtain ⟨w,rfl⟩ := g.onto y
  have ex : (F^c) (ι v) = ι ((D^c) v) := (Base.power A f c v).symm
  have ey : g'.q (ι w) = i (g.q w) := rfl
  have kx : (F^r) (ι ((D^c) v)) = 0 := by rw [← Base.power,hx,map_zero]
  have ky : (parameter I c ^ r) (i (g.q w)) = 0 := by
    have e := LiftGap.powers (Transport.comm A T j u f φ ψ hc hd c h) r (g.q w)
    exact e.symm.trans (by rw [hy,map_zero])
  rw [Descend.evaluate g _ _ hx hy v w rfl rfl,
    Descend.evaluate g' _ _ kx ky (ι v) (ι w) ex ey]
  exact Transport.balanced A T j u f φ ψ hc hd (r+c) h _ _ (Descend.lifted hx rfl) (high g hy)

local notation "χ" => φ.comp f.res
local notation "hd₀" => Change.local_char f φ hc

theorem action (h : ∀ z, u (f.top z) = j z) (g : SAV.GK E) (y : Target J c) :
    Transport.map A T j u f φ χ hc hd₀ c h
      ((Pass.act c (Full.law A T j φ hc)).act (f.res g) y) =
      (Pass.act c (Full.law A T u χ hd₀)).act g
        (Transport.map A T j u f φ χ hc hd₀ c h y) := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad J c) y
  exact congrArg (project (Balanced.form A T u χ hd₀) c)
    (Change.map_action A f φ⁻¹ (Reflect.locally φ hc) g v)

end MRScout.DualBase
#print axioms MRScout.DualBase.compatibility
#print axioms MRScout.DualBase.action
