import MRField.Release.Bridge.ArithmeticKummer

/-!
# Realizing a local inertia restriction by a valuation

At a place away from p, Hilbert 90 gives a local root x. Its p-th
power is a nonzero local field element. Matching its absolute value to
the n-th power multiplies the requested inertia restriction by n.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace ECPoints.Global.Kummer
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT.Kummer
open Selmer Selmer.Bar Selmer.Primitive Filter Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [NeZero p]
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

omit [NumberField K] [NeZero p] in
theorem local_ratio (hn : ¬ℓ ∣ p) (g : localGal K ι) (hg : g.val ∈ inertia ℓ)
    {x y : Qpbar ℓ} (nx : x ≠ 0) (ny : y ≠ 0)
    (hx : x^p ∈ localField K ι) (hy : y^p ∈ localField K ι)
    (hnm : ‖x^p‖ = ‖y^p‖) : g.val x / x = g.val y / y := by
  have hnorm : ‖(x/y)^p‖ = 1 := by
    rw [div_pow,norm_div,hnm,div_self (norm_ne_zero_iff.mpr (pow_ne_zero p ny))]
  have hfix := (mem_localField K ι).mp ((localField K ι).div_mem hx hy) g.val g.property
  have eq := inertia_fix_of_unit hn hg hnorm (by rwa [div_pow])
  rw [map_div₀,div_eq_div_iff ((map_ne_zero _).mpr ny) ny] at eq
  rw [div_eq_div_iff nx ny,eq,mul_comm x]

omit [NeZero p] in
theorem completion_witness {x : (Qpbar ℓ)ˣ} (hx : x.val ^ p ∈ localField K ι) :
    ∃ u : (Place.fin (finPlace K ι)).Completionˣ, ‖u.val‖ = ‖x.val^p‖ := by
  obtain ⟨u,hu⟩ := (completionEquiv K ι).surjective ⟨x.val ^ p,hx⟩
  have h : localMap K ι u = x.val ^ p := congrArg Subtype.val hu
  have ne : u ≠ 0 := fun e => (pow_ne_zero p x.ne_zero) (by rw [← h,e]; exact map_zero (localMap K ι))
  exact ⟨Units.mk0 u ne,(norm_localMap ι u).symm.trans (congrArg norm h)⟩

theorem match_inertia (hn : ¬ℓ ∣ p)
    {b : localGal K ι → ZMod p} (hb : LC₁ (𝓝) b)
    (d : s1 ((tateLine K p).comp (resK K ι)) b = 0) :
    ∃ u : (Place.fin (finPlace K ι)).Completionˣ,
      ∀ (n : ℕ) (a : Kˣ), ‖ι (inclQbar K a)‖ = ‖u.val‖ ^ n →
        ∀ g : localGal K ι, g.val ∈ inertia ℓ → cocycle p a (resK K ι g) = n • b g := by
  obtain ⟨x,hx,eq⟩ := local_witness ι hb d
  obtain ⟨u,hu⟩ := completion_witness ι hx
  refine ⟨u, fun n a ha g hg => injective_tateChar p (ι.injective ?_)⟩
  have he : ι (root p a) ^ p = ι (inclQbar K a) := by rw [← map_pow,root_pow]
  have hf : ι (root p a) ^ p ∈ localField K ι := by
    rw [he]
    exact emb_mem_localField K ι _ a.val.property
  rw [char_local,AddChar.map_nsmul_eq_pow,map_pow,eq,div_pow,← map_pow]
  refine local_ratio ι hn g hg ((map_ne_zero _).mpr (root_ne a))
    (pow_ne_zero n x.ne_zero) hf ?_ ?_
  · rw [pow_right_comm]
    exact pow_mem hx n
  · rw [he,ha,hu,pow_right_comm x.val n p,norm_pow (x.val ^ p) n]

end ECPoints.Global.Kummer

#print axioms ECPoints.Global.Kummer.match_inertia
