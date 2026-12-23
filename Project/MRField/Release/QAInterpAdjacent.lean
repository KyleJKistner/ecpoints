import MRField.Release.QAInterpRestriction

/-! Residual vanishing at both primes of a switch outside the index.
Only the coefficient and the next coefficient are needed, also after
scaling. The opposite face is computed by the exact difference step. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d q b₀ h₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (c₀ : Trace A p t)
  (B H : Finset (Fin l))
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "Z" => fun S => F.corner Y (vertex u v S)

variable {y : SAV.GK k → Trace A p t}
  (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)

local notation "φ" => atVertex G₀ u v side B
local notation "τ" => optionMark F E Y
local notation "γ" => actSign p t side (generator (p^(t+1)))

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (f : Trace A p t →ₗ[Coeff.O p t] V) (inc : P →ₗ[Coeff.O p t] V)
    (reg : regular (Coeff.pi p t) V) (inj : Function.Injective inc)
    (image : ∀ z : V, Coeff.pi p t ^ d • z ∈ LinearMap.range f)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range inc)
    (field : TrivialAt A (p^n) K) (enough : d + (1+b₀) ≤ n)
    (ρ : SAV.GK k → Module.End (Coeff.O p t) V)
    (ρ' : SAV.GK k → Module.End (Coeff.O p t) P)
    (af : ∀ g x, f (actionOn A p t g x) = ρ g (f x))
    (ci : ∀ g x, inc (ρ' g x) = ρ g (inc x))

include reserve ok reg inj image inside field enough af ci in
theorem adjacent (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (i : Fin l) (hi : i ∉ H) (hb : i ∉ B) (ne : u i ≠ v i)
    (hit : ∀ S ⊆ insert i H, F.favorable (Z (B ∪ S)))
    (same : ∀ S ⊆ insert i H, F.color (Z (B ∪ S)) = F.color (Z B))
    (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (z : SAV.GK k → P) (fy : ∀ g, f (y g) = Coeff.pi p t ^ h₀ • inc (z g))
    (y' : SAV.GK k → Trace A p t)
    (hy' : diff X B (insert i H) = Coeff.pi p t ^ #(insert i H) • y')
    (z' : SAV.GK k → P) (fy' : ∀ g, f (y' g) = Coeff.pi p t ^ h₀ • inc (z' g))
    (a : Fin M) (ha : a = u i ∨ a = v i) (g : SAV.GK k)
    (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    z g ∈ multiples (Coeff.pi p t) 1 P := by
  let π := Coeff.pi p t
  let yy := y + π • y'
  let zz := z + π • z'
  have dy : diff X (insert i B) H = π^#H • yy := by
    rw [step _ _ _ _ hi,card_insert_of_notMem hi,pow_succ (Coeff.pi p t),mul_smul,hy] at hy'
    unfold yy
    rw [smul_add,add_comm (π^#H • y)]
    exact sub_eq_iff_eq_add.mp hy'
  have dz (g : SAV.GK k) : f (yy g) = π^h₀ • inc (zz g) := by
    dsimp only [yy,zz,Pi.add_apply,Pi.smul_apply]
    rw [map_add,map_smul,fy,fy',map_add,map_smul,smul_add,smul_comm π (π^h₀)]
  let L := multiples π 1 P
  have near (g : SAV.GK k) : z g ∈ L ↔ zz g ∈ L := by
    have h : π • z' g ∈ L := ⟨z' g,by rw [pow_one]⟩
    exact ⟨fun h₀ => L.add_mem h₀ h,fun h₁ => by
      change z g + π • z' g ∈ L at h₁
      simpa only [add_sub_cancel_right] using L.sub_mem h₁ h⟩
  have low (S : Finset (Fin l)) (hS : S ⊆ H) := hit S (hS.trans (subset_insert _ _))
  have lc (S : Finset (Fin l)) (hS : S ⊆ H) := same S (hS.trans (subset_insert _ _))
  have high (S : Finset (Fin l)) (hS : S ⊆ H) :
      F.favorable (Z (insert i B ∪ S)) := by
    rw [insert_union,← union_insert]
    exact hit _ (insert_subset_insert i hS)
  have hc (S : Finset (Fin l)) (hS : S ⊆ H) :
      F.color (Z (insert i B ∪ S)) = F.color (Z (insert i B)) := by
    rw [insert_union,← union_insert,same _ (insert_subset_insert i hS)]
    have hh := same {i} (singleton_subset_iff.mpr (mem_insert_self _ _))
    rw [union_singleton] at hh
    exact hh.symm
  have u0 : vertex u v B i = u i := by simp [vertex,hb]
  have u1 : vertex u v (insert i B) i = v i := by simp [vertex]
  rcases ha with rfl|rfl
  · have hz := face_omitted F j ht side E Y u v c₀ (insert i B) H high reserve apart
      dy i hi (u i) (by rw [u1]; exact ne.symm)
    have hτ : zz (τ i (u i)) = 0 := Scaled.cancel inc reg inj (h := h₀) _
      ((dz (τ i (u i))).symm.trans (by rw [hz,map_zero]))
    refine scaled_close F j ht side E Y u v c₀ B H low lc reserve ok f inc reg inj
      image inside field enough ρ ρ' af ci hy z fy i hi _ u0 ?_ g hg
    exact (near _).mpr (by rw [hτ]; exact L.zero_mem)
  · have hz := face_omitted F j ht side E Y u v c₀ B H low reserve apart
      hy i hi (v i) (by rw [u0]; exact ne)
    have hτ : z (τ i (v i)) = 0 := Scaled.cancel inc reg inj (h := h₀) _
      ((fy (τ i (v i))).symm.trans (by rw [hz,map_zero]))
    apply (near g).mpr
    refine scaled_close F j ht side E Y u v c₀ (insert i B) H high hc reserve ok f inc reg inj
      image inside field enough ρ ρ' af ci dy zz dz i hi _ u1 ?_ g hg
    exact (near _).mp (by rw [hτ]; exact L.zero_mem)

end QAInterp
#print axioms QAInterp.adjacent
