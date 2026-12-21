import Bridge.LocalPointLog
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-!
# Local point groups over arbitrary finite extensions

The additive logarithm pulls small open integral lattices back to the
elliptic curve. This yields an additive chart of rank [L : ℚ_q] and
computes the exact index of all prime-power multipliers.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.RankCircuits.XL.Reef

namespace Chart.LogDisk
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
  {G M : Type*} [AddCommGroup G] [AddCommGroup M] {c : Chart F G}
  {q : ℕ} {r : ℝ} (D : c.LogDisk q r)
  (i : M →+ F) (hi : ∀ x, i x ∈ Set.range D.log)

def lift : M →+ D.group := AddMonoidHom.mk' (fun x => (hi x).choose) fun x y =>
  D.injective (by rw [map_add D.log,(hi x).choose_spec,(hi y).choose_spec,(hi (x+y)).choose_spec,map_add])

theorem log_lift (x : M) : D.log (D.lift i hi x) = i x := (hi x).choose_spec

def embed : M →+ G := D.group.subtype.comp (D.lift i hi)

include hi in
theorem embed_injective (h : Function.Injective i) : Function.Injective (D.embed i hi) := by
  intro x y he
  apply h
  rw [← D.log_lift i hi x,← D.log_lift i hi y]
  exact congrArg D.log (Subtype.ext he)

include hi in
theorem embed_index (h : Set.range i ∈ 𝓝 0) : (D.embed i hi).range.FiniteIndex := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  apply c.finite
  filter_upwards [Metric.closedBall_mem_nhds (0:F) D.pos,Metric.ball_mem_nhds (0:F) hε]
    with t ht he'
  have ht' : ‖t‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using ht
  let x := (⟨c.pt t,D.contains ht'⟩ : D.group)
  have hlog : D.log x ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right,D.norm_log]
    change ‖c.par (c.pt t)‖ < ε
    rw [D.inverse _ ht']
    simpa only [Metric.mem_ball,dist_zero_right] using he'
  obtain ⟨y,hy⟩ := he hlog
  exact ⟨y,congrArg Subtype.val (D.injective ((D.log_lift i hi y).trans hy))⟩

theorem embed_natural (a : G →+ G) (s : F →+* F) (hs : Continuous s)
    (ha : ∀ x, c.par (a x) = s (c.par x))
    (hmem : ∀ x ∈ D.group, a x ∈ D.group) (x y : M) (hxy : i y = s (i x)) :
    a (D.embed i hi x) = D.embed i hi y := by
  let z := D.lift i hi x
  let w := (⟨a z.val,hmem _ z.property⟩ : D.group)
  have e : D.log w = D.log (D.lift i hi y) := by
    rw [D.natural a s hs ha z w rfl,D.log_lift i hi y,hxy]
    exact congrArg s (D.log_lift i hi x)
  exact congrArg Subtype.val (D.injective e)

end Chart.LogDisk

namespace Extension
variable (q : ℕ) [Fact q.Prime] (L : Type*) [NormedField L] [NormedAlgebra ℚ_[q] L]

/-- Enhance the given norm, keeping its algebraic structure definitionally. -/
abbrev nt : NontriviallyNormedField L := .mk (by
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm ℚ_[q]
  exact ⟨algebraMap ℚ_[q] L x,by rwa [norm_algebraMap']⟩)

variable [FiniteDimensional ℚ_[q] L]

theorem exists_lattice (E : WeierstrassCurve L) [E.IsElliptic] :
    ∃ i : (Fin (Module.finrank ℚ_[q] L) → ℤ_[q]) →+ Pt E,
      Function.Injective i ∧ i.range.FiniteIndex := by
  let : NontriviallyNormedField L := nt q L
  let : ProperSpace L := FiniteDimensional.proper ℚ_[q] L
  let : CharZero L := Algebra.charZero_of_charZero ℚ_[q] L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[q]
  obtain ⟨r,D,_⟩ := (chart E).exists_logDisk
    (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) (Local.norm_p_lt_one q L)
    (Eventually.of_forall (fun _ => True.intro))
  obtain ⟨i,inj,hi,op⟩ := exists_small_padic_lattice
    (p := q) (E := L) (d := Module.finrank ℚ_[q] L) rfl D.opens
  exact ⟨D.embed i hi,D.embed_injective i hi inj,D.embed_index i hi op⟩

variable {q} {n k : ℕ}

/-- Index of multiplication by n on every free integral lattice, with
the exponent k determined by the q-adic norm of n. -/
theorem lattice_index (d : ℕ) (hn : n ≠ 0)
    (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖) :
    (nsmulAddMonoidHom (α := Fin d → ℤ_[q]) n).range.index = q^(k*d) := by
  let f : (Fin d → ℤ_[q]) →+ Fin d → ZMod (q^k) :=
    AddMonoidHom.mk' (fun x j => PadicInt.toZModPow k (x j))
      (fun x y => funext fun j => map_add _ (x j) (y j))
  have sur : Function.Surjective f := by
    intro y
    choose x hx using fun j => ZMod.ringHom_surjective
      (PadicInt.toZModPow (p := q) k) (y j)
    exact ⟨x,funext hx⟩
  have nz : (n : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : (nsmulAddMonoidHom (α := Fin d → ℤ_[q]) n).range = f.ker := by
    ext x
    rw [AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      funext j
      change PadicInt.toZModPow k (n • y j) = 0
      rw [Chart.Good.mod_zero hk,nsmul_eq_mul,PadicInt.coe_mul,PadicInt.coe_natCast,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (y j).property
    · intro hx
      have hy (j : Fin d) : ‖(x j : ℚ_[q]) / n‖ ≤ 1 := by
        rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr nz),one_mul]
        exact (Chart.Good.mod_zero hk _).mp (congrFun hx j)
      let y : Fin d → ℤ_[q] := fun j => ⟨_,hy j⟩
      refine ⟨y,funext fun j => ?_⟩
      apply Subtype.ext
      change ((n • y j : ℤ_[q]) : ℚ_[q]) = _
      rw [nsmul_eq_mul,PadicInt.coe_mul,PadicInt.coe_natCast]
      exact mul_div_cancel₀ _ nz
  rw [h,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur,AddSubgroup.card_top,
    Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_fin,pow_mul]

theorem via_lattice {G : Type*} [AddCommGroup G] {d : ℕ}
    (i : (Fin d → ℤ_[q]) →+ G) (hi : Function.Injective i) [i.range.FiniteIndex]
    (hn : n ≠ 0) (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖) :
    Finite (AddSubgroup.torsionBy G (n : ℤ)) ∧
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) n).range) ∧
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) n).range) =
      q^(k*d) * Nat.card (AddSubgroup.torsionBy G (n : ℤ)) := by
  let m := nsmulAddMonoidHom (α := G) n
  let a := nsmulAddMonoidHom (α := Fin d → ℤ_[q]) n
  have hmap : i.range.map m ≤ i.range := by
    rintro _ ⟨x,hx,rfl⟩
    exact i.range.nsmul_mem hx _
  have hT (x) (hx : x ∈ i.range) (h : m x = 0) : x = 0 := by
    obtain ⟨y,rfl⟩ := hx
    have he : n • y = 0 := hi (by rw [map_nsmul,map_zero]; exact h)
    have hz : y = 0 := by
      funext j
      have e : n • y j = 0 := congrFun he j
      rw [nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hn)
    rw [hz,map_zero]
  have hrel : (i.range.map m).relIndex i.range = q^(k*d) := by
    have e : i.range.map m = a.range.map i := by
      rw [← AddMonoidHom.range_comp,← AddMonoidHom.range_comp]
      exact congrArg AddMonoidHom.range (AddMonoidHom.ext (fun x => (map_nsmul i n x).symm))
    have h := AddSubgroup.relIndex_map_map_of_injective a.range ⊤ hi
    rw [AddSubgroup.map_top,AddSubgroup.relIndex_top_right] at h
    exact e ▸ h.trans (lattice_index d hn hk)
  have heq : m.ker = AddSubgroup.torsionBy G (n : ℤ) := by
    ext x
    exact AddSubgroup.torsionBy.nsmul_iff.symm
  obtain ⟨hf,h⟩ := transfer i.range m hmap hT
  rw [heq] at hf
  rw [hrel,heq,AddSubgroup.index_eq_card] at h
  refine ⟨hf, Nat.finite_of_card_ne_zero ?_, h⟩
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (Fact.out : q.Prime).ne_zero) Nat.card_pos.ne'

variable (q)

theorem index_of_norm (E : WeierstrassCurve L) [E.IsElliptic] (hn : n ≠ 0)
    (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖) :
    Finite (AddSubgroup.torsionBy (Pt E) (n : ℤ)) ∧
    Finite (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) n).range) ∧
    Nat.card (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) n).range) =
      q^(k * Module.finrank ℚ_[q] L) * Nat.card (AddSubgroup.torsionBy (Pt E) (n : ℤ)) := by
  obtain ⟨i,hi,hf⟩ := exists_lattice q L E
  exact via_lattice i hi hn hk

lemma norm_prime_power (p m : ℕ) (hp : p.Prime) :
    ‖((p^m : ℕ) : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ (if p = q then m else 0)‖ := by
  rw [Nat.cast_pow]
  by_cases h : p = q
  · simp [h]
  · rw [ite_eq_right h,pow_zero,norm_one,norm_pow,Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes Fact.out hp).mpr (Ne.symm h)),one_pow]

theorem prime_power_index (E : WeierstrassCurve L) [E.IsElliptic] (p m : ℕ) (hp : p.Prime) :
    Nat.card (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) (p^m)).range) =
      p^((if p = q then m else 0) * Module.finrank ℚ_[q] L) *
        Nat.card (AddSubgroup.torsionBy (Pt E) ((p^m : ℕ) : ℤ)) := by
  have h := (index_of_norm q L E (pow_ne_zero _ hp.ne_zero)
    (norm_prime_power q p m hp)).2.2
  by_cases e : p = q <;> simpa [e] using h

end Extension
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Extension.exists_lattice
#print axioms ECPoints.PadicChart.Extension.index_of_norm
#print axioms ECPoints.PadicChart.Extension.prime_power_index
