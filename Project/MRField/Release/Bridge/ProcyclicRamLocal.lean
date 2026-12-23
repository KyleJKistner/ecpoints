import MRField.Release.Bridge.ProcyclicRamCharacter

/-!
# The ramification character has the prescribed inertia values

Compare a local Hilbert 90 witness x directly to the global radical r.
We use exponent p^(m+1) on both sides. This avoids moving the local
cochains up the tower, and proves the assertion for arbitrary embeddings.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Selmer.Bar
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime] {D : FinPlace K → ℤ} {S : Set (FinPlace K)}
  {ℓ : ℕ} [Fact ℓ.Prime]

namespace DivisorRoot
variable (R : DivisorRoot p D) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
  (ι : qbar →+* Qpbar ℓ)

omit [Fact p.Prime] in
theorem norm_global (v : FinPlace K) :
    v.abv R.u = ((v.step ^ (-D v)) ^ R.d) ^ (p^R.m) := by
  rw [(valuation_iff v R.u _).mp (R.ord v), ← mul_neg, ← mul_neg,
    zpow_mul', zpow_natCast, zpow_mul', zpow_natCast]

include away

theorem eta_local (hv : finPlace K ι ∉ S) (g : localGal K ι) (hi : g.val ∈ inertia ℓ) :
    ι (tateChar p (R.eta (resK K ι g))) = g.val (ι R.root) / ι R.root := by
  have h := inertiaAt_le_ramKernel S hv (show resK K ι g ∈ inertiaAt K ι from ⟨g,hi,rfl⟩)
  rw [R.eta_kernel away h,map_div₀,coe_resK,resQ_apply]

theorem eta_witness (hv : finPlace K ι ∉ S) {x : (Qpbar ℓ)ˣ}
    (hx : x.val^p ∈ localField K ι)
    (he : ‖x.val^p‖ = (finPlace K ι).step ^ (-D (finPlace K ι)))
    (g : localGal K ι) (hi : g.val ∈ inertia ℓ) :
    ι (tateChar p (R.eta (resK K ι g))) = (g.val x.val / x.val)^R.d := by
  have hn := away_power S away (R.m+1) _ hv
  rw [resPrime_finPlace] at hn
  have hroot : (ι R.root) ^ (p^(R.m+1)) = ι (inclQbar K R.u) := by
    rw [← map_pow,R.root_pow]
  have hmem : (ι R.root) ^ (p^(R.m+1)) ∈ localField K ι := by
    rw [hroot]
    exact emb_mem_localField K ι _ R.u.val.property
  have e : (x.val ^ R.d) ^ (p^(R.m+1)) = ((x.val ^ p) ^ R.d) ^ (p^R.m) := by
    rw [pow_succ',pow_mul,pow_right_comm x.val R.d p]
  rw [R.eta_local away ι hv g hi,div_pow,← map_pow]
  refine Kummer.local_ratio ι hn g hi ((map_ne_zero _).mpr R.root_ne)
    (pow_ne_zero R.d x.ne_zero) hmem ?_ ?_
  · rw [e]
    exact pow_mem (pow_mem hx R.d) _
  · rw [hroot,e,norm_pow,norm_pow _ R.d,he]
    have h := R.norm_global (finPlace K ι)
    rw [abv_finPlace] at h
    exact h

theorem eta_zero (hv : finPlace K ι ∉ S) (hd : D (finPlace K ι) = 0)
    (g : localGal K ι) (hi : g.val ∈ inertia ℓ) :
    R.eta (resK K ι g) = 0 := by
  have h := R.eta_witness away ι hv (x := 1) (by simp) (by simp [hd]) g hi
  apply injective_tateChar p
  apply ι.injective
  rw [h]
  simp

end DivisorRoot

/-- A single integer at the specified place controls the entire inertia
restriction. The comparison works for every realization of the divisor. -/
theorem ram_target (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (ι : qbar →+* Qpbar ℓ) (hv : finPlace K ι ∉ S)
    {b : localGal K ι → ZMod p} (hb : LC₁ (𝓝) b)
    (d : s1 ((tateLine K p).comp (resK K ι)) b = 0) :
    ∃ n : ℤ, ∀ (D : FinPlace K → ℤ) (R : DivisorRoot p D),
      D (finPlace K ι) = n → ∀ g : localGal K ι, g.val ∈ inertia ℓ →
        R.eta (resK K ι g) = b g := by
  obtain ⟨x,hx,eq⟩ := Kummer.local_witness ι hb d
  obtain ⟨u,hu⟩ := Kummer.completion_witness ι hx
  refine ⟨(finPlace K ι).ord u,fun D R hd g hi => ?_⟩
  have he : ‖x.val^p‖ = (finPlace K ι).step ^ (-D (finPlace K ι)) := by
    rw [hd,← hu,FinPlace.norm_eq]
  apply injective_tateChar p
  apply ι.injective
  rw [R.eta_witness away ι hv hx he g hi,← eq,← map_pow,← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,R.residue,one_mul]

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.ram_target
