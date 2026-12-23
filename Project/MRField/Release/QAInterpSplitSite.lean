import MRField.Release.QAInterpFrobenius

/-! The degree-one place in the panel hypothesis forces the entire
decomposition group to fix the chosen splitting field, for every
prolongation of a selected site. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Local Prime.PIT IntermediateField
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
    {j : Fin l}

theorem split_extension (y : F.OptionAt j) :
    ∃ ι : qbar →+* Qpbar (F.prime y).resPrime.val, finPlace (Arch.number k) ι = F.prime y ∧
      localGal K ι = ⊤ := by
  obtain ⟨⟨v,he,hd⟩,_⟩ := (kind_at (zero_lt_one.trans_le e.scale.lower) y.val.prop.1).2.2
  have he' : v.resPrime = (F.prime y).resPrime :=
    (FinPlace.resPrime_comap _ _).symm.trans (congrArg FinPlace.resPrime he)
  have hv : v ∈ ones K (F.prime y).resPrime := mem_filter.mpr
    ⟨mem_pPlaces.mpr (congrArg Subtype.val he'),hd⟩
  let ι := Frobenius.choose ⟨v,hv⟩
  have hv' : finPlace K ι = v := Frobenius.chosen ⟨v,hv⟩
  refine ⟨ι,?_,Frobenius.local_top (s.safe _ (F.outside y)) (by rwa [hv'])⟩
  rw [← comap_finPlace ι h,hv']
  exact he

theorem split_dec (y : F.OptionAt j) (D : Marks k) (g : SAV.GK k)
    (hg : g ∈ dec D (F.prime y)) : Arch.group k g ∈ GKrel (Arch.number k) K := by
  obtain ⟨ι,hw,ht⟩ := split_extension F y
  obtain ⟨a,ha⟩ := exists_conjFrob ((D.above _).trans hw.symm)
  have mem : MulAut.conj a (Arch.group k g) ∈ GKrel (Arch.number k) K := by
    obtain ⟨u,hu⟩ := (ha.decomp _).mp hg
    rw [← hu]
    exact (mem_localGal K ι).mp (show u.val ∈ localGal K ι from ht.ge (Subgroup.mem_top _))
  have hh := s.gal.conj_mem _ mem a⁻¹
  change MulAut.conj a⁻¹ (MulAut.conj a (Arch.group k g)) ∈ GKrel (Arch.number k) K at hh
  rwa [map_inv,MulAut.inv_apply_self] at hh

theorem split_old {L : IntermediateField ℚ ℂ} (hl : L ≤ K)
    (y : F.OptionAt j) (D : Marks k) (g : SAV.GK k) (hg : g ∈ dec D (F.prime y)) :
    Arch.group k g ∈ GKrel (Arch.number k) L :=
  GK_antitone hl (split_dec F y D g hg)

end QAInterp
#print axioms QAInterp.split_extension
#print axioms QAInterp.split_dec
#print axioms QAInterp.split_old
