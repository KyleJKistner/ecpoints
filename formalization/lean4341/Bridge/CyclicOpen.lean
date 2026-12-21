import Bridge.CyclicSection

/-!
# Reduction to a partial primitive over a finite field extension

Let L/K be finite and unramified off S. The two ramification kernels
are the same inside the absolute group. For descent it suffices to solve
the left differential on that kernel over L and the conjugation formula
on one inertia subgroup per omitted place of K.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : ℕ} [Fact p.Prime] (S : Set (FinPlace K)) (hKL : K ≤ L)
local notation "r" => Subgroup.inclusion (GK_antitone hKL)

def upstairs (S : Set (FinPlace K)) (hKL : K ≤ L) : Set (FinPlace L) :=
  {w | w.comap (inc hKL) ∈ S}

local notation "T" => upstairs S hKL

omit [Fact p.Prime] in
theorem upstairs_away (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    ∀ w ∉ (T), ¬(FinPlace.resPrime w).val ∣ p := by
  intro w hw
  simpa only [FinPlace.resPrime_comap] using away (w.comap (inc hKL)) hw

theorem upstairs_place {q : ℕ} [Fact q.Prime] (ι : qbar →+* Qpbar q) :
    finPlace L ι ∈ (T) ↔ finPlace K ι ∈ S := by
  change (finPlace L ι).comap (inc hKL) ∈ S ↔ _
  rw [comap_finPlace]

theorem ram_map_le : (ramKernel (T)).map (r) ≤ ramKernel S := by
  refine Subgroup.map_le_iff_le_comap.mpr (ramKernel_le (T)
    ((show IsClosed (ramKernel S : Set (GK K)) from inferInstance).preimage
      (continuous_subtype_val.subtype_mk _)) ?_)
  intro q _ ι hi
  rintro _ ⟨g,hg,rfl⟩
  let a : localGal K ι :=
    ⟨g.val,(mem_localGal K ι).mpr (GK_antitone hKL ((mem_localGal L ι).mp g.property))⟩
  exact inertiaAt_le_ramKernel S (fun h => hi ((upstairs_place S hKL ι).mpr h))
    (show (r) (resK L ι g) ∈ inertiaAt K ι from ⟨a,hg,rfl⟩)

theorem ram_map_eq (unram : ramKernel S ≤ GKrel K L) :
    (ramKernel (T)).map (r) = ramKernel S := by
  refine le_antisymm (ram_map_le S hKL) (ramKernel_le S ?_ ?_)
  · have hc : Continuous (r) := continuous_subtype_val.subtype_mk _
    exact ((show IsClosed (ramKernel (T) : Set (GK L)) from inferInstance).isCompact.image hc).isClosed
  intro q _ ι hi
  rintro _ ⟨g,hg,rfl⟩
  have h : resK K ι g ∈ GKrel K L :=
    unram (inertiaAt_le_ramKernel S hi ⟨g,hg,rfl⟩)
  let a : localGal L ι := ⟨g.val,(mem_localGal L ι).mpr h⟩
  have hl : finPlace L ι ∉ (T) := fun e => hi ((upstairs_place S hKL ι).mp e)
  exact ⟨resK L ι a,inertiaAt_le_ramKernel (T) hl ⟨a,hg,rfl⟩,rfl⟩

def translate (z : GK K → GK K → ZMod p) (g i : GK K) (x : ZMod p) : ZMod p :=
  tateLine K p g * x + z (g*i*g⁻¹) g - z g i

def Compatible (z : GK K → GK K → ZMod p) (b : GK L → ZMod p) : Prop :=
  ∀ v ∉ S, ∀ i ∈ inertiaGroup v, ∀ g : GK K, ∃ a j : GK L,
    (r) a = i ∧ (r) j = g*i*g⁻¹ ∧ b j = translate z g i (b a)

theorem descend_open (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (unram : ramKernel S ≤ GKrel K L) (z : cycles (tateLine K p) (𝓝))
    {b : GK L → ZMod p} (hb : LC₁ (𝓝) b)
    (left : ∀ i ∈ ramKernel (T), ∀ j,
      s1 (tateLine L p) b i j = z.val ((r) i) ((r) j))
    (equiv : Compatible S hKL z.val b) :
    ∃ w, inflate S away w = (absoluteConditions K p).cls z := by
  obtain ⟨R⟩ := hasSection (r)
  have inj : Injective (r) := fun _ _ he => Subtype.ext (congrArg (fun g : GK K => g.val) he)
  have op : IsOpenMap (r) := (isOpen_GK L).isOpenMap_inclusion (GK_antitone hKL)
  have cr : Continuous (r) := continuous_subtype_val.subtype_mk _
  obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
  let B := R.extend (tateLine K p) z.val b
  have he (a : GK L) : B ((r) a) = b a := R.extend_image inj hd a
  have hl (i : GK K) (hi : i ∈ ramKernel S) (g : GK K) :
      s1 (tateLine K p) B i g = z.val i g := by
    rw [← ram_map_eq S hKL unram] at hi
    obtain ⟨a,ha,rfl⟩ := hi
    exact R.extend_left inj hd a (left a ha) g
  refine descend_on_inertia S away z
    (R.extend_lc inj op cr (lc_tateLine K p) hz hb) hl ?_
  intro v hv i hi g
  obtain ⟨a,j,ha,hj,e⟩ := equiv v hv i hi g
  rw [← he j,← he a,hj,ha,translate] at e
  have hn := Subgroup.Normal.conj_mem (inferInstance : (ramKernel S).Normal) i
    (inertiaGroup_le_ramKernel S hv hi) g
  have t := hl _ hn g
  rw [s1,show tateLine K p (g*i*g⁻¹) = 1 from ramKernel_tate S p away hn,
    one_mul,inv_mul_cancel_right,e] at t
  rw [s1]
  linear_combination t

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.descend_open
