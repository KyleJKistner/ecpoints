import MRField.Release.ScoutDualBase

/-!
# A local condition for a dual class

The equality of the two descriptions of the condition removes all local
complex embeddings from the test. A quotient boundary lifts to an ordinary
boundary after changing representatives separately at each group element.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
namespace MRScout.DualTest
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
  (hc : IsLocallyConstant φ) (c : ℕ)
local notation "G" => SAV.GK K
local notation "V" => Points p a P
local notation "W" => Points p a Q
local notation "ι" => Change.embed A p a f
local notation "J" => Balanced.form A T j φ hc
local notation "χ" => φ.comp f.res
local notation "hd" => Change.local_char f φ hc
local notation "I" => Balanced.form A T u χ hd
local notation "σ" => Change.model A (χ)⁻¹ (Reflect.locally χ hd)

def test (y : G → Target J c) : Prop :=
  ∃ w : W, ∀ g : SAV.GK E, ∃ v : V,
    project J c v = y (f.res g) ∧ ι v = (σ).boundary w g

omit [Algebra E ℂ] [IsScalarTower k E ℂ] in
theorem from_host (z : G → V) (hz : z ∈ Change.test A φ⁻¹ (Reflect.locally φ hc) f) :
    test A T j f φ hc c (fun g => project J c (z g)) := by
  obtain ⟨w,hw⟩ := hz
  exact ⟨w,fun g => ⟨z (f.res g),rfl,(congrFun hw g).symm⟩⟩

theorem iff_boundary (h : ∀ z, u (f.top z) = j z) (y : G → Target J c) :
    test A T j f φ hc c y ↔
      ∃ t, (Pass.act c (Full.law A T u χ hd)).boundary t =
        fun g => Transport.map A T j u f φ χ hc hd c h (y (f.res g)) := by
  let m := Transport.map A T j u f φ χ hc hd c h
  have onto (z : Target J c) : ∃ v, project J c v = z :=
    QuotientAddGroup.mk'_surjective _ z
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨project I c w,funext fun g => ?_⟩
    obtain ⟨v,hv,ev⟩ := hw g
    rw [Pass.boundary]
    change project I c ((σ).boundary w g) = m (y (f.res g))
    rw [← hv,← ev]
    rfl
  · rintro ⟨t,ht⟩
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (rad I c) t
    refine ⟨w,fun g => ?_⟩
    obtain ⟨v,hv⟩ := onto (y (f.res g))
    have eq : project I c ((σ).boundary w g) = m (y (f.res g)) :=
      (Pass.boundary c (Full.law A T u χ hd) g w).symm.trans (congrFun ht g)
    have err : (σ).boundary w g - ι v ∈ rad I c := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change project I c (_ - _) = 0
      rw [map_sub,eq,← hv]
      exact sub_self _
    obtain ⟨z,kz,hz⟩ := Transport.lift A f c _ ((mem _).mp err).1
    have zero : project J c z = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact (Transport.radical A T j u f φ χ hc hd c h z).mp (hz.symm ▸ err)
    refine ⟨z+v,?_,?_⟩
    · rw [map_add,zero,zero_add,hv]
    · rw [map_add,hz,sub_add_cancel]

end MRScout.DualTest
#print axioms MRScout.DualTest.iff_boundary
