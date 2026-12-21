import Bridge.HaarFiniteJetRead

/-!
# From one-pair comparisons to the mixed target

At each selected position retain the prescribed top-degree sum in the
old variables after removing the new one. To read any nonempty set of
positions, use its last position in the order of the search. The trivial
coefficient follows from minimality of the presentation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open ECPoints.Statement DualNumber TrivSqZeroExt
open scoped Classical

section Order

variable {Q : Type} [Fintype Q] (r : Q → ℕ)

def earlier (q : Q) : Finset Q := Finset.univ.filter fun i => r i < r q

theorem earlier_fresh (q : Q) : q ∉ earlier r q := by simp [earlier]

theorem earlier_last [DecidableEq Q] (hr : Function.Injective r) (T : Finset Q) (ht : T.Nonempty) :
    ∃ q ∈ T, T.erase q ⊆ earlier r q := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image T r ht
  refine ⟨q, hq, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (hmax _ hm) (fun he => hne (hr he))

end Order

variable {p : Nat.Primes} {k d j l m : ℕ} {I R : Type} [CommRing R]
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)
local notation "K" => Coef.standard p.val k

/-- The specified one-pair target over the old coefficient ring. -/
def jetTarget (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l)
    (V : ResidualMatrix p d) : Matrix (Fin d) (Fin d) (PrefixRing p j l) :=
  Matrix.of fun a b => polynomial (j - 1) (stepCoeff P q (columnCoeff (V a b)))

variable [Fintype I] [DecidableEq I]

/-- Match the integral matrix with one finite realizing matrix, coefficient
by coefficient over the residue field. -/
def SameResidues (Δ : SwitchMatrix p k d I) (ρ : R →+* ZMod p.val)
    (A : Matrix (Fin d) (Fin d) (GroupRing R (Γ))) : Prop :=
  ∀ a b g, (K).C.ρ (coeff (Δ a b) g) = ρ (coeff (A a b) g)

/-- The actual dual-number conclusion of the fixed-model theorem,
with its Frobenius target identified with the prescribed matrix. -/
def JetPattern (ρ : R →+* ZMod p.val) (A : Matrix (Fin d) (Fin d) (GroupRing R (Γ)))
    (u : Fin j × Fin l ↪ I) (r : Fin j × Fin l → ℕ) (V : ResidualMatrix p d) : Prop :=
  ∀ q, A.map (jetRead k ρ u (earlier r q) q) =
    Selmer.Pairing.deform 0 (jetTarget (earlier r q) q V)

theorem JetPattern.coefficient {ρ : R →+* ZMod p.val}
    {A : Matrix (Fin d) (Fin d) (GroupRing R (Γ))}
    {u : Fin j × Fin l ↪ I} {r : Fin j × Fin l → ℕ} {V : ResidualMatrix p d}
    (h : JetPattern ρ A u r V) (hr : Function.Injective r)
    (T : Finset (Fin j × Fin l)) (ht : T.Nonempty) (hj : T.card ≤ j) (a b : Fin d) :
    squareCoeff (fun g => ρ (coeff (A a b) g))
      (fun g i c => switchPowers g (u (i, c))) T = columnCoeff (V a b) T := by
  obtain ⟨q, hq, hsub⟩ := earlier_last r hr T ht
  have he := congrArg (fun M => (M a b).snd) (h q)
  simp only [Matrix.map_apply, jetRead_snd u _ q ρ _ (earlier_fresh r q),
    Selmer.Pairing.deform_snd, jetTarget, Matrix.of_apply] at he
  have hm : (T.erase q).card ≤ j - 1 := by
    rw [Finset.card_erase_of_mem hq]
    exact Nat.sub_le_sub_right hj 1
  have hc := (polynomial_eq_iff _ _).mp he (T.erase q) hm
  have pick (f : Finset (Fin j × Fin l) → ZMod p.val) :
      stepCoeff (earlier r q) q f (T.erase q) = f T := by
    unfold stepCoeff
    rw [ite_eq_left hsub, Finset.insert_erase hq]
  rw [pick, pick] at hc
  exact hc


theorem JetPattern.read {ρ : R →+* ZMod p.val}
    {A : Matrix (Fin d) (Fin d) (GroupRing R (Γ))}
    {u : Fin j × Fin l ↪ I} {r : Fin j × Fin l → ℕ} {V : ResidualMatrix p d}
    (h : JetPattern ρ A u r V) (hr : Function.Injective r) (hj : 0 < j)
    {Δ : SwitchMatrix p k d I} (hs : SameResidues Δ ρ A)
    (hmin : Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0) :
    ReadPattern Δ u V := by
  apply (readPattern_iff Δ u V).mpr
  intro T hT
  ext a b
  have he : squareCoeff (fun g => (K).C.ρ (coeff (Δ a b) g))
      (fun g i c => switchPowers g (u (i, c))) T = columnCoeff (V a b) T := by
    rcases T.eq_empty_or_nonempty with rfl | ht
    · have hn (c : Fin l) : (∅ : Finset (Fin j × Fin l)) ≠ graph (fun _ => c) := by
        intro he
        have he' := congrArg Finset.card he
        rw [Finset.card_empty, graph_card, Fintype.card_fin] at he'
        exact hj.ne he'
      have hzero : (K).C.ρ (∑ g, coeff (Δ a b) g * (1 : Γ →* CycloRing p k) g) = 0 :=
        congrFun (congrFun hmin a) b
      simpa only [squareCoeff, Finset.prod_empty, columnCoeff, ite_eq_right (hn _),
        Finset.sum_const_zero, map_sum, MonoidHom.one_apply, mul_one] using hzero
    · have he' := h.coefficient hr T ht hT a b
      simpa only [show (fun g => (K).C.ρ (coeff (Δ a b) g)) =
          (fun g => ρ (coeff (A a b) g)) from funext (hs a b)] using he'
  simpa only [matrixCoeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.ite_apply, Matrix.zero_apply, squareCoeff, columnCoeff, residueCoefficients,
    switchCoeff, Matrix.of_apply, mul_comm] using he

/-- Different target searches may use different orders of their successful
positions. They all require the same finite realizing matrix. -/
def JetTargets (m l : ℕ) (ρ : R →+* ZMod p.val)
    (A : Matrix (Fin d) (Fin d) (GroupRing R (Γ))) : Prop :=
  ∀ w : Target d m, ∃ (u : Fin w.order × Fin l ↪ I) (r : Fin w.order × Fin l → ℕ),
    Function.Injective r ∧ JetPattern ρ A u r (w.matrix p)

theorem JetTargets.read {ρ : R →+* ZMod p.val}
    {A : Matrix (Fin d) (Fin d) (GroupRing R (Γ))} (h : JetTargets m l ρ A)
    {Δ : SwitchMatrix p k d I} (hs : SameResidues Δ ρ A)
    (hmin : Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0) :
    ReadTargets m l Δ := by
  intro w
  obtain ⟨u, r, hr, hstep⟩ := h w
  exact ⟨u, hstep.read hr w.positive hs hmin⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.earlier_last
#print axioms ECPoints.Conductor.HaarFinite.JetPattern.coefficient
#print axioms ECPoints.Conductor.HaarFinite.JetPattern.read
#print axioms ECPoints.Conductor.HaarFinite.JetTargets.read
