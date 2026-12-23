import MRField.Release.ScoutDualLocal

/-!
# Transporting the fixed quotient across a field extension

The ShaAV torsion descent theorem gives all the torsion coordinates.
This identifies the finite radicals and the selected quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6900
namespace MRScout.Transport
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

omit [Algebra K ℂ] [IsScalarTower k K ℂ] [Algebra E ℂ] [IsScalarTower k E ℂ] in
theorem lift (w : W) (hw : (F ^ r) w = 0) : ∃ x : V, (D ^ r) x = 0 ∧ ι x = w := by
  let : CharZero k := (algebraMap k ℂ).charZero
  let h := Orbit.ramified p a (pointAction A E) (1 : SAV.GK E →* Indices p a)
    (IsLocallyConstant.const (1 : Indices p a))
  have hq (i : Indices p a) : ∃ v : P, p^r • v = 0 ∧ A.map f.top v = w.val i :=
    SAV.PowAPI.desc A (pow_pos hp.out.pos r) f.top (w.val i) (Normal.coord (h.killed hw) i)
  choose g _hg hg using hq
  have hi : g ∈ integral (LastStep p a) P := by
    intro i
    apply A.map_injective f.top
    rw [map_zero,Orbit.trace,map_sum]
    simp_rw [hg]
    exact w.property i
  let x : V := ⟨g,hi⟩
  have ex : ι x = w := Subtype.ext (funext hg)
  refine ⟨x,Change.injective A p a f ?_,ex⟩
  rw [Base.power,ex,hw,map_zero]

theorem balanced (h : ∀ z, u (f.top z) = j z) (x y : V)
    (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0) :
    Base.push f ((J).b r x y).toMul = ((I).b r (ι x) (ι y)).toMul :=
  Base.value A T j u f φ ψ hc hd r h x (Reflect.rev y) hx (Reflect.killed y hy)

theorem radical (h : ∀ z, u (f.top z) = j z) (y : V) :
    ι y ∈ rad I r ↔ y ∈ rad J r := by
  constructor
  · rintro ⟨k,e⟩
    have ky : (D ^ r) y = 0 := Change.injective A p a f (by rw [Base.power,k,map_zero])
    refine ⟨ky,fun x hx => ?_⟩
    have kx : (F^r) (ι x) = 0 := by rw [← Base.power,hx,map_zero]
    have ep := balanced A T j u f φ ψ hc hd r h x y hx ky
    have ev : Base.push f ((J).b r x y).toMul = 1 := ep.trans (congrArg Additive.toMul (e _ kx))
    apply Additive.toMul.injective
    apply Units.ext
    exact f.top.injective ((congrArg Units.val ev).trans (map_one f.top).symm)
  · rintro ⟨k,e⟩
    refine ⟨by rw [← Base.power,k,map_zero],fun w hw => ?_⟩
    obtain ⟨x,hx,rfl⟩ := lift A f r w hw
    apply Additive.toMul.injective
    have v := balanced A T j u f φ ψ hc hd r h x y hx k
    rw [e x hx] at v
    exact v.symm.trans (map_one _)

variable (c : ℕ)
def map (h : ∀ z, u (f.top z) = j z) : Target J c →+ Target I c :=
  QuotientAddGroup.lift (rad J c) ((project I c).comp ι) (by
    intro y hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      ((radical A T j u f φ ψ hc hd c h y).mpr hy))

theorem inject (h : ∀ z, u (f.top z) = j z) :
    Function.Injective (map A T j u f φ ψ hc hd c h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad J c) y
  change project I c (ι v) = 0 → project J c v = 0
  intro hv
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ((radical A T j u f φ ψ hc hd c h v).mp ((QuotientAddGroup.eq_zero_iff _).mp hv))

theorem comm (h : ∀ z, u (f.top z) = j z) (y : Target J c) :
    map A T j u f φ ψ hc hd c h (parameter J c y) =
      parameter I c (map A T j u f φ ψ hc hd c h y) := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad J c) y
  exact congrArg (project I c) (Change.delta_map A p a f v)

end MRScout.Transport
#print axioms MRScout.Transport.lift
#print axioms MRScout.Transport.radical
#print axioms MRScout.Transport.comm
