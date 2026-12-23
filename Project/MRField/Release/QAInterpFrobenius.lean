import MRField.Release.QAInterpPatch

/-! The choice of a Frobenius lift uses only one option and its
prescribed prolongation. Its value on any character having the same
restriction to inertia is the corresponding local value at the pole. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local Ray Primes Auxiliary Primes.Cells Finset
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (D : Marks k) (w : Site k)
  (χ : Character k) {S : Finset (Site k)} {α : (Arch.number k)ˣ}

def LiftAt (σ : SAV.GK k) :=
  IsGeoFrobK (Arch.number k) (D.emb w) (Arch.group k σ)⁻¹

theorem frob_at_pole (h : Pole S w α) :
    ∃ σ : SAV.GK k, LiftAt D w σ ∧ χ σ = label w α (Arch.idele k χ) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have hm : Match (Arch.marks k χ) (Arch.idele k χ) := GalChar.match_hecke _
  have he := (hm.localInfo (D.emb w)).frobenius
  rw [D.above w] at he
  obtain ⟨g,hg,hχ⟩ := he.ge ⟨_,h.normalized,rfl⟩
  refine ⟨(Arch.group k).symm g,?_,hχ⟩
  rwa [LiftAt,MulEquiv.apply_symm_apply]

variable {D w} {σ : SAV.GK k}

theorem LiftAt.mem (h : LiftAt D w σ) : σ ∈ dec D w :=
  (decompAt _ _).inv_mem_iff.mp (IsGeoFrobK.mem_decompAt h)

theorem LiftAt.unramified (h : LiftAt D w σ) (pole : Pole S w α)
    (hu : (Arch.idele k χ).Unramified w) :
    χ σ = label w α (Arch.idele k χ) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have hm : Match (Arch.marks k χ) (Arch.idele k χ) := GalChar.match_hecke _
  have hu' : (Arch.idele k χ).Unramified (finPlace (Arch.number k) (D.emb w)) := by
    rwa [D.above w]
  have eq := hm.euler (D.emb w) hu' h
  rw [D.above w] at eq
  change (Arch.idele k χ).euler w = χ ((Arch.group k).symm (Arch.group k σ)) at eq
  rw [MulEquiv.symm_apply_apply] at eq
  rw [label_apply,hu.component_eq,pole.normalized,zpow_one,eq]

theorem LiftAt.same (h : LiftAt D w σ) (pole : Pole S w α)
    (χ₀ : Character k) (h₀ : χ₀ σ = label w α (Arch.idele k χ₀))
    (unit : reading w (Arch.idele k χ) = reading w (Arch.idele k χ₀)) :
    χ σ = label w α (Arch.idele k χ) := by
  have hu : reading w (Arch.idele k (χ / χ₀)) = 1 := by
    rw [map_div,map_div,unit,div_self']
  have outside := Ray.silent.mp hu
  rw [Cond.mem_ram,not_not] at outside
  have eq := LiftAt.unramified (χ / χ₀) h pole outside
  rw [Char.div_apply,map_div,map_div,← h₀] at eq
  exact (div_left_inj' (χ₀.ne_zero σ)).mp eq

theorem LiftAt.full (h : LiftAt D w σ)
    (H : Subgroup (SAV.GK k)) (cl : IsClosed (H : Set (SAV.GK k)))
    (hi : Ambient.inertiaRegion (D.emb w) k ≤ H) (hf : σ ∈ H) :
    ∀ g ∈ dec D w, g ∈ H := by
  let U := H.comap (Arch.group k).symm.toMonoidHom
  have hu : IsClosed (U : Set (GK (Arch.number k))) := cl.preimage (Arch.continuous_back _)
  have hs : Arch.group k σ ∈ U := by
    change (Arch.group k).symm (Arch.group k σ) ∈ H
    rwa [MulEquiv.symm_apply_apply]
  have hd : decompAt (Arch.number k) (D.emb w) ≤ U :=
    IsGeoFrobK.decompAt_le h hu (fun _ he => hi ⟨_,he,rfl⟩) (U.inv_mem hs)
  intro g hg
  have e : (Arch.group k).symm (Arch.group k g) ∈ H := hd hg
  rwa [MulEquiv.symm_apply_apply] at e

variable {p t m l : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (F : r.Panel e.event) (E : ByOption F) {j : Fin l}

def optionFrob (y : F.OptionAt j) : SAV.GK k :=
  (frob_at_pole (E j y) (F.prime y) (optionChar F y) (F.normalized y)).choose

theorem optionFrob_spec (y : F.OptionAt j) :
    LiftAt (E j y) (F.prime y) (optionFrob F E y) ∧
    optionChar F y (optionFrob F E y) = label (F.prime y) (F.pole y)
      (Arch.idele k (optionChar F y)) :=
  (frob_at_pole (E j y) (F.prime y) (optionChar F y) (F.normalized y)).choose_spec

theorem vertex_frob (z : F.Vertex) (j : Fin l) :
    F.χ z (optionFrob F E (z j)) =
      label (F.prime (z j)) (F.pole (z j)) (Arch.idele k (F.χ z)) := by
  have hs := optionFrob_spec F E (z j)
  exact LiftAt.same _ hs.1 (F.normalized _) _ hs.2 (site_reading F z j)

end QAInterp
#print axioms QAInterp.frob_at_pole
#print axioms QAInterp.LiftAt.mem
#print axioms QAInterp.LiftAt.same
#print axioms QAInterp.LiftAt.full
#print axioms QAInterp.optionFrob_spec
#print axioms QAInterp.vertex_frob
