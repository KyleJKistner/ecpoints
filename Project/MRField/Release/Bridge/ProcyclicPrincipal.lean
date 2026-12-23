import MRField.Release.Bridge.ProcyclicRadical

/-!
# Principalization modulo p without enlarging the allowed support

A single radical works at all places over each original place. We
also retain a p-th root of this radical for comparing inertia on the
full ramification kernel. The p-th root itself need not lie in the
allowed extension.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} {D : FinPlace K → ℤ} {S : Set (FinPlace K)}

/-- An exact class-number multiple normalized for reduction modulo p. -/
structure DivisorRoot (p : ℕ) (D : FinPlace K → ℤ) where
  m : ℕ
  d : ℕ
  u : Kˣ
  residue : (d : ZMod p) = 1
  ord : ∀ v, valuation v u = ((p^m : ℕ) : ℤ) * (d * D v)

namespace DivisorRoot
variable [Fact p.Prime] (R : DivisorRoot p D)

theorem exists_of_finite (p : ℕ) [Fact p.Prime] (D : FinPlace K → ℤ)
    (fin : {v | D v ≠ 0}.Finite) : Nonempty (DivisorRoot p D) := by
  obtain ⟨m,d,u,hd,h⟩ := realize_power p D fin
  exact ⟨m,d,u,hd,h⟩

def root : qbar := CFT.Kummer.root (p^(R.m+1)) R.u

theorem root_ne : R.root ≠ 0 := CFT.Kummer.root_ne R.u

theorem root_pow : R.root ^ (p^(R.m+1)) = inclQbar K R.u := CFT.Kummer.root_pow R.u

theorem radical_pow : (R.root ^ p) ^ (p^R.m) = inclQbar K R.u := by
  rw [← pow_mul,← pow_succ',R.root_pow]

theorem radical_fixed (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    ramKernel S ≤ rootStabilizer K (R.root ^ p) :=
  fixed_root S (away_power S away R.m) (fun v _ => ⟨_,R.ord v⟩) R.radical_pow

/-- The chosen finite field can also contain all roots of unity of
order p^(m+1), though only the radical is needed for the valuation. -/
theorem extension (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧
      (GKrel K L).Normal ∧ ramKernel S ≤ GKrel K L ∧
      GKrel K L ≤ rootStabilizer K (R.root ^ p) ⊓ (tateLine K (p^(R.m+1))).ker := by
  apply galois_inside S
  · exact (rootStabilizer_open K _).inter
      (((IsLocallyConstant.iff_eventually_eq _).mpr
        (lc_tateLine K (p^(R.m+1)))).isOpen_fiber 1)
  · exact le_inf (R.radical_fixed away)
      (ramKernel_tate S _ (away_power S away (R.m+1)))

variable [NumberField L]

theorem valuation_root (hKL : K ≤ L) {a : Lˣ} (ha : inclQbar L a = R.root ^ p)
    (w : FinPlace L) : valuation w a =
      (w.relE (inc hKL) : ℤ) * (R.d * D (w.comap (inc hKL))) := by
  have he : (inclQbar L a)^(p^R.m) = inclQbar K R.u := by
    rw [ha,R.radical_pow]
  apply mul_left_cancel₀ (show ((p^R.m : ℕ) : ℤ) ≠ 0 by
    exact_mod_cast (pow_ne_zero R.m (NeZero.ne p)))
  rw [← valuation_pow,power_in_extension hKL he,valuation_map,R.ord]
  exact mul_left_comm _ _ _

theorem valuation_outside (hKL : K ≤ L) (nr : ramKernel S ≤ GKrel K L)
    {a : Lˣ} (ha : inclQbar L a = R.root ^ p) (w : FinPlace L)
    (hw : w.comap (inc hKL) ∉ S) :
    valuation w a = (R.d : ℤ) * D (w.comap (inc hKL)) := by
  rw [R.valuation_root hKL ha, (ramKernel_le_GKrel_iff S hKL).mp nr w hw,
    Nat.cast_one, one_mul]

end DivisorRoot

/-- Principalization modulo p in a finite Galois subextension of the
allowed tower. The same nonzero element realizes every outside valuation
simultaneously, at every place above the base. -/
theorem principalize (S : Set (FinPlace K)) (p : ℕ) [Fact p.Prime]
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (D : FinPlace K → ℤ) (fin : {v | D v ≠ 0}.Finite) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L) (a : Lˣ),
      (GKrel K L).Normal ∧ ramKernel S ≤ GKrel K L ∧ L ≤ MaxUnramified.field S ∧
      ∀ w : FinPlace L, w.comap (inc hKL) ∉ S →
        (valuation w a : ZMod p) = (D (w.comap (inc hKL)) : ZMod p) := by
  obtain ⟨R⟩ := DivisorRoot.exists_of_finite p D fin
  obtain ⟨L,hL,hKL,nrml,nr,h⟩ := R.extension away
  obtain ⟨a,ha⟩ := unit_of_fixed_root hKL (pow_ne_zero p R.root_ne) (h.trans inf_le_left)
  refine ⟨L,hL,hKL,a,nrml,nr,(MaxUnramified.le_field_iff S hKL).mpr
    ((ramKernel_le_GKrel_iff S hKL).mp nr),fun w hw => ?_⟩
  rw [R.valuation_outside hKL nr ha w hw,Int.cast_mul,Int.cast_natCast,R.residue,one_mul]

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.DivisorRoot.radical_fixed
#print axioms ECPoints.Global.Procyclic.DivisorRoot.valuation_root
#print axioms ECPoints.Global.Procyclic.principalize
