import MRField.Release.QAInterpCutGraph

/-! The neighboring face controls the residual restriction at both changing options. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

variable {T : Cut (matrixGrid F j ht Y) u v side ρ z shift j J'}
  {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
  (B H : Finset (Fin l)) {y : SAV.GK k → V}
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
local notation "Z" => fun S => F.corner Y (QAInterp.vertex u v S)
local notation "φ" => atVertex G₀ u v side B
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P] (E : ByOption F)
    (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)
    (sub : P →ₗ[Coeff.O p t] V) (inj : Function.Injective sub)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range sub)
    (field : TrivialAt A (p^d) K) (enough : 1+b₀ ≤ d)
    (ρ' : SAV.GK k →* Module.End (Coeff.O p t) P)
    (stable : ∀ g x, sub (ρ' g x) = ρ g (sub x))
local notation "τ" => optionMark F E Y
include onT same reserve ok inj inside field enough stable

theorem OnTrace.adjacent (i : Fin l) (hi : i ∉ H) (hb : i ∉ B) (ne : u i ≠ v i)
    {w : Dig π n V} (mu : T.Marked i (u i) (τ i (u i)) w)
    (mv : T.Marked i (v i) (τ i (v i)) w)
    (hh : B ∪ insert i H ⊂ D) (hy : diff X B H = π^#H • y)
    (v₀ : SAV.GK k → P) (fy : ∀ g, y g = π^h₀ • sub (v₀ g))
    (y' : SAV.GK k → V) (hy' : diff X B (insert i H) = π^#(insert i H) • y')
    (v₁ : SAV.GK k → P) (fy' : ∀ g, y' g = π^h₀ • sub (v₁ g))
    (a : Fin M) (ha : a = u i ∨ a = v i) (g : SAV.GK k)
    (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    v₀ g ∈ multiples π 1 P := by
  let yy := y + π • y'
  let zz := v₀ + π • v₁
  have dy : diff X (insert i B) H = π^#H • yy := by
    rw [step _ _ _ _ hi,card_insert_of_notMem hi,pow_succ π,mul_smul,hy] at hy'
    unfold yy
    rw [smul_add,add_comm (π^#H • y)]
    exact sub_eq_iff_eq_add.mp hy'
  have dz (g : SAV.GK k) : yy g = π^h₀ • sub (zz g) := by
    dsimp only [yy,zz,Pi.add_apply,Pi.smul_apply]
    rw [fy,fy',map_add,map_smul,smul_add,smul_comm π (π^h₀)]
  let L := multiples π 1 P
  have near (g : SAV.GK k) : v₀ g ∈ L ↔ zz g ∈ L := by
    have h : π • v₁ g ∈ L := ⟨v₁ g,by rw [pow_one]⟩
    exact ⟨fun h₀ => L.add_mem h₀ h,fun h₁ => by
      change v₀ g + π • v₁ g ∈ L at h₁
      simpa only [add_sub_cancel_right] using L.sub_mem h₁ h⟩
  have low : B ∪ H ⊂ D := Finset.ssubset_of_subset_of_ssubset
    (union_subset subset_union_left ((subset_insert _ _).trans subset_union_right)) hh
  have high : insert i B ∪ H ⊂ D := by rwa [insert_union,← union_insert]
  have u0 : QAInterp.vertex u v B i = u i := by simp [QAInterp.vertex,hb]
  have u1 : QAInterp.vertex u v (insert i B) i = v i := by simp [QAInterp.vertex]
  rcases ha with rfl|rfl
  · have hz := mu.vanish (insert i B) H high dy hi (by rw [u1]; exact ne.symm)
    have hτ : zz (τ i (u i)) = 0 :=
      Scaled.cancel sub T.reg inj (h := h₀) _ ((dz _).symm.trans hz)
    refine onT.scaled_graph same B H E reserve ok sub inj inside field enough ρ' stable
      low hy v₀ fy i hi _ u0 ?_ g hg
    exact (near _).mpr (by rw [hτ]; exact L.zero_mem)
  · have hz := mv.vanish B H low hy hi (by rw [u0]; exact ne)
    have hτ : v₀ (τ i (v i)) = 0 :=
      Scaled.cancel sub T.reg inj (h := h₀) _ ((fy _).symm.trans hz)
    apply (near g).mpr
    refine onT.scaled_graph same (insert i B) H E reserve ok sub inj inside field enough ρ' stable
      high dy zz dz i hi _ u1 ?_ g hg
    exact (near _).mp (by rw [hτ]; exact L.zero_mem)

end QAInterp.Cut
#print axioms QAInterp.Cut.OnTrace.adjacent
