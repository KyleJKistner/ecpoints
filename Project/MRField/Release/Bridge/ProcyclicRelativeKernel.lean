import MRField.Release.Bridge.ProcyclicRescale

/-!
# The relative cyclic kernel on the actual Galois cochains

A continuous scalar two-cocycle becomes a coboundary over the kernel of
a surjective cyclic character precisely when, up to a continuous boundary,
it is the Kummer cup with this character. The formula is valid for every
nonzero modulus, and the number field need not contain roots of unity.

The index convention in ProcyclicShift puts y on the right, so the unit
in K is the direct product of the Hilbert 90 witnesses in ProcyclicIntegral.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [NeZero p]
  (y : GK K →* Multiplicative (ZMod p))
  {z : GK K → GK K → ZMod p}

/-- The cyclic relative kernel calculation, in additive Tate coordinates. -/
theorem relative_kernel (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0)
    {b : y.ker → ZMod p} (hb : LC₁ (𝓝) b)
    (db : s1 ((tateLine K p).comp y.ker.subtype) b = fun g h => z g.val h.val) :
    ∃ (a : Kˣ) (c : GK K → ZMod p), LC₁ (𝓝) c ∧
      s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd := by
  have C := scalar_cycle (lc_tateLine K p) hz hd
  obtain ⟨x,X⟩ := Relative.shifted_table hy sur C ⟨b,hb,db⟩
  obtain ⟨α,hα⟩ := X.diff_cycle.units hy sur
  obtain ⟨a,d,e⟩ := Relative.integrate_units hα
  obtain ⟨r,R,hr⟩ := Relative.descend_ratio hy
    (w := fun g i => Relative.diff x g i - Kummer.cocycle p a g) e
  refine ⟨a,X.solve R (Kummer.cocycle p a) (fun g i => ?_)⟩
  rw [hr,sub_sub_cancel]

/-- Conversely, every displayed representative splits on the character kernel. -/
theorem split_cup {a : Kˣ} {c : GK K → ZMod p} (hc : LC₁ (𝓝) c)
    (dc : s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd) :
    ∃ b : y.ker → ZMod p, LC₁ (𝓝) b ∧
      s1 ((tateLine K p).comp y.ker.subtype) b = fun g h => z g.val h.val := by
  refine ⟨c ∘ y.ker.subtype,fun g => continuous_subtype_val.continuousAt (hc g.val),?_⟩
  funext g h
  have eq := congrFun (congrFun dc g.val) h.val
  have yh : (y h.val).toAdd = 0 := Relative.in_kernel.mpr h.property
  change s1 (tateLine K p) c g.val h.val = z g.val h.val
  simpa only [yh,mul_zero,sub_zero] using eq

theorem relative_kernel_iff (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0) :
    (∃ b : y.ker → ZMod p, LC₁ (𝓝) b ∧
      s1 ((tateLine K p).comp y.ker.subtype) b = fun g h => z g.val h.val) ↔
    ∃ (a : Kˣ) (c : GK K → ZMod p), LC₁ (𝓝) c ∧
      s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd :=
  ⟨fun ⟨_,hb,db⟩ => relative_kernel y hy sur hz hd hb db,
    fun ⟨_,_,hc,dc⟩ => split_cup y hc dc⟩

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.relative_kernel
#print axioms ECPoints.Global.Procyclic.relative_kernel_iff
