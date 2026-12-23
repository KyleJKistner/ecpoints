import MRField.Release.Bridge.ProcyclicShift
import MRField.Release.Bridge.ArithmeticKummer
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Ninety

/-!
# Hilbert 90 on a cyclic array of cosets

CentralLift.ninety is applied to the stabilizer. Transporting a witness
over the orbit gives units α(i) expressing a shifted one-cocycle by
gα(i) / α(i+y(g)). The p-th roots of unity need not lie in K.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic.Relative
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {K : IntermediateField ℚ ℂ} {p : ℕ}

/-- The Galois action on multiplicative units used throughout. -/
def spinK (K : IntermediateField ℚ ℂ) : GK K →* MulAut qbarˣ :=
  spin.comp (GK K).subtype

theorem spinK_lc (u : qbarˣ) : IsLocallyConstant (fun g : GK K => spinK K g u) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) u.val) g.val
  exact ((continuous_subtype_val.tendsto g).eventually h).mono fun _ e => Units.ext e

/-- Package the standard Tate character as a character into units. -/
def rootChar (p : ℕ) : AddChar (ZMod p) qbarˣ where
  toFun a := Units.mk0 _ (tateChar_ne_zero a)
  map_zero_eq_one' := Units.ext (AddChar.map_zero_eq_one _)
  map_add_eq_mul' x y := Units.ext (AddChar.map_add_eq_mul _ x y)

theorem rootChar_spin (g : GK K) (a : ZMod p) :
    rootChar p (tateLine K p g * a) = spinK K g (rootChar p a) :=
  Units.ext (gal_tateChar g.val a).symm

theorem rootChar_pow (a : ZMod p) : rootChar p a ^ p = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact tateChar_pow a

theorem rootChar_inj (p : ℕ) [NeZero p] : Injective (rootChar p) :=
  fun _ _ e => injective_tateChar p (congrArg Units.val e)

theorem rootChar_exists [NeZero p] {u : qbarˣ} (h : u ^ p = 1) :
    ∃ a : ZMod p, rootChar p a = u := by
  obtain ⟨a,ha⟩ := exists_tateChar (n := p)
    (z := u.val) (by rw [← Units.val_pow_eq_pow_val,h]; rfl)
  exact ⟨a,Units.ext ha⟩

theorem pow_surjective (p : ℕ) [NeZero p] (u : qbarˣ) : ∃ t : qbarˣ, t ^ p = u := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq u.val (NeZero.pos p)
  have ne : t ≠ 0 := by
    rintro rfl
    exact u.ne_zero (ht.symm.trans (zero_pow (NeZero.ne p)))
  exact ⟨Units.mk0 t ne,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ht)⟩

/-- We use the g(c)/c convention. -/
theorem hilbert {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (π : D →* GQ) (hc : Continuous π) (hi : Injective π)
    (f : D → qbarˣ) (hl : IsLocallyConstant f)
    (hm : ∀ g h, f (g*h) = spin (π g) (f h) * f g) :
    ∃ c : qbarˣ, ∀ g, f g = spin (π g) c / c := by
  have one : f 1 = 1 := by
    have e := hm 1 1
    rw [one_mul,map_one,map_one,MulAut.one_apply] at e
    exact (mul_right_cancel (e.symm.trans (one_mul _).symm))
  obtain ⟨u,hu⟩ := ninety π hc f (fun g h => (hm g h).trans (mul_comm _ _))
    ((hl.eventually_eq 1).mono fun _ e => e.trans one)
    (fun g hg => by rw [hi (hg.trans (map_one π).symm),one])
  refine ⟨u⁻¹,fun g => ?_⟩
  rw [hu,map_inv,inv_div_inv]


variable {y : GK K →* Multiplicative (ZMod p)}
  {a : GK K → ZMod p → ZMod p}

/-- Characterize a shifted one-cocycle by units indexed by the cyclic quotient.
No assumption on roots of unity in K is needed. -/
theorem ArrowCycle.units (A : ArrowCycle y (tateLine K p) a) (hy : LC₁ (𝓝) y)
    (sur : Surjective y) :
    ∃ α : ZMod p → qbarˣ, ∀ g i,
      rootChar p (a g i) = spinK K g (α i) / α (i + index y g) := by
  let π := (GK K).subtype.comp y.ker.subtype
  have closed : IsClosed (y.ker : Set (GK K)) :=
    ((IsLocallyConstant.iff_eventually_eq _).mpr hy).isClosed_fiber 1
  let : CompactSpace y.ker := isCompact_iff_compactSpace.mp closed.isCompact
  let f (g : GK K) := rootChar p (a g 0)
  have mul (g h : GK K) :
      f (g*h) = spinK K g (f h) * rootChar p (a g (index y h)) := by
    dsimp only [f]
    rw [A.mul,zero_add,AddChar.map_add_eq_mul,rootChar_spin]
  have lc : IsLocallyConstant f := (A.lc 0).comp (rootChar p)
  have m (g h : y.ker) :
      f (g.val * h.val) = spin (π g) (f h.val) * f g.val := by
    rw [mul,in_kernel.mpr h.property]
    rfl
  obtain ⟨c,hc⟩ := hilbert π (continuous_subtype_val.comp continuous_subtype_val)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun g => f g.val)
    (lc.comp_continuous continuous_subtype_val) m
  let d (g : GK K) := spinK K g c / f g
  have same (g h : GK K) (e : index y g = index y h) : d g = d h := by
    have he : g⁻¹*h ∈ y.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
      exact Multiplicative.toAdd.injective e
    let t : y.ker := ⟨_,he⟩
    have et : f t.val = spinK K t.val c / c := hc t
    have eq : h = g*t.val := (mul_inv_cancel_left _ _).symm
    rw [eq]
    dsimp only [d]
    rw [mul,in_kernel.mpr t.property,et,map_mul,MulAut.mul_apply,map_div]
    change spinK K g c / f g = _ / (_ * f g)
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  obtain ⟨r,hr⟩ := (index_surjective sur).hasRightInverse
  let α (i : ZMod p) := d (r i)
  have hα (g : GK K) : α (index y g) = d g := same _ _ (hr _)
  refine ⟨α,fun g i => ?_⟩
  have e := hα (g*r i)
  rw [index_mul,hr,add_comm] at e
  rw [e]
  change _ = spinK K g (d (r i)) / d (g*r i)
  dsimp only [d]
  rw [map_div,mul,map_mul,MulAut.mul_apply,hr]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul]
  abel

end ECPoints.Global.Procyclic.Relative
#print axioms ECPoints.Global.Procyclic.Relative.hilbert
#print axioms ECPoints.Global.Procyclic.Relative.ArrowCycle.units
