import MRField.Release.QAInterpQuiet
import OAI.NumberTheory.RankCircuits.XL.North.Squall

/-! A single reading detects open subgroups of prime-to-residue
exponent on inertia. No normality assumption on the subgroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QAInterp
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local Filter OAI.NumberTheory.RankCircuits.XL
open scoped Classical

theorem mem_of_powers {G : Type} [Group G] {H : Subgroup G} {g : G} {n d : ℕ}
    (cop : n.Coprime d) (hn : g ^ n ∈ H) (hd : g ^ d ∈ H) : g ∈ H := by
  have e : (1 : ℤ) = n * n.gcdA d + d * n.gcdB d := by
    simpa only [cop.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab n d
  rw [← zpow_one g]
  rw [e,zpow_add,zpow_mul,zpow_mul g (d : ℤ),zpow_natCast,zpow_natCast]
  exact H.mul_mem (H.zpow_mem hn _) (H.zpow_mem hd _)

variable {r : Nat.Primes} {n : ℕ}

theorem mem_north (g : GQp r.val) :
    g ∈ North.inertia r ↔ g ∈ Local.inertia r.val :=
  (North.mem_inertia_iff _).trans mem_inertia_iff_norm.symm

theorem local_detector (r : Nat.Primes) :
    ∃ t ∈ Local.inertia r.val, ∀ H : Subgroup (GQp r.val), IsOpen (H : Set (GQp r.val)) →
      ∀ n : ℕ, ¬ r.val ∣ n → (∀ g ∈ Local.inertia r.val, g ^ n ∈ H) →
      t ∈ H → Local.inertia r.val ≤ H := by
  obtain ⟨t,ht,he⟩ := North.choose_tide r
  refine ⟨t,(mem_north _).mp ht,fun H ho n hn hp hm g hg => ?_⟩
  apply North.generates_tide ht he H (H.isClosed_of_isOpen ho) _ hm ((mem_north _).mpr hg)
  intro u hu
  obtain ⟨b,hb⟩ := ((North.wild_tendsto hu).eventually (ho.mem_nhds H.one_mem)).exists
  exact mem_of_powers (((r.prop.coprime_iff_not_dvd).mpr hn).pow_left b) hb
    (hp u ((mem_north _).mp (North.wild_le_inertia r hu)))

variable {k : Type} [Field k] [NumberField k]

def DetectAt (ι : qbar →+* Qpbar r.val) (g : SAV.GK k) :=
  ∀ H : Subgroup (SAV.GK k), IsOpen (H : Set (SAV.GK k)) → ∀ n : ℕ, ¬ r.val ∣ n →
    (∀ u ∈ Ambient.inertiaRegion ι k, u ^ n ∈ H) →
    g ∈ H → Ambient.inertiaRegion ι k ≤ H

theorem global_detector (ι : qbar →+* Qpbar r.val)
    (clear : Local.inertia r.val ≤ localGal (Arch.number k) ι) :
    ∃ t ∈ Ambient.inertiaRegion ι k, DetectAt ι t := by
  let G := localGal (Arch.number k) ι
  let f := (Arch.group k).symm.toMonoidHom.comp (resK (Arch.number k) ι)
  have hf : Continuous f := (Arch.continuous_back _).comp (continuous_resK _ _)
  have hi (u : G) (hu : u.val ∈ Local.inertia r.val) : f u ∈ Ambient.inertiaRegion ι k :=
    ⟨_,⟨u,hu,rfl⟩,rfl⟩
  obtain ⟨t,ht,he⟩ := local_detector r
  refine ⟨f ⟨t,clear ht⟩,hi _ ht,fun H ho n hn hp hm => ?_⟩
  let B := (H.comap f).map G.subtype
  have hb : IsOpen (B : Set (GQp r.val)) :=
    (isOpen_localGal (Arch.number k) ι).isOpenEmbedding_subtypeVal.isOpenMap _ (ho.preimage hf)
  have hall : Local.inertia r.val ≤ B := by
    apply he B hb n hn _ ⟨⟨t,clear ht⟩,hm,rfl⟩
    intro u hu
    refine ⟨(⟨u,clear hu⟩ : G) ^ n,?_,rfl⟩
    change f _ ∈ H
    rw [map_pow]
    exact hp _ (hi _ hu)
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  obtain ⟨v,hv,hvu⟩ := hall (show u.val ∈ Local.inertia r.val from hu)
  have e : v = u := Subtype.ext hvu
  subst v
  exact hv

def DetectsInertia (D : Marks k) (w : Site k) := DetectAt (D.emb w) (D.τ w)

theorem marks_exist (emb : ∀ w : Site k, qbar →+* Qpbar w.resPrime.val)
    (above : ∀ w, finPlace (Arch.number k) (emb w) = w) :
    ∃ D : Marks k, D.emb = emb ∧ ∀ w : Site k,
      Frobenius.Clear (Arch.number k) w.resPrime → DetectsInertia D w := by
  have ex (w : Site k) : ∃ t ∈ Ambient.inertiaRegion (emb w) k,
      Frobenius.Clear (Arch.number k) w.resPrime → DetectAt (emb w) t := by
    by_cases h : Frobenius.Clear (Arch.number k) w.resPrime
    · obtain ⟨t,ht,hd⟩ := global_detector (k := k) (emb w) (h (emb w))
      exact ⟨t,ht,fun _ => hd⟩
    exact ⟨1,Subgroup.one_mem _,fun hc => (h hc).elim⟩
  choose τ hτ hd using ex
  refine ⟨⟨emb,above,τ,?_⟩,rfl,hd⟩
  intro w
  obtain ⟨g,hg,e⟩ := hτ w
  change (Arch.group k).symm g = _ at e
  rw [← e,MulEquiv.apply_symm_apply]
  exact hg

def tameMarks (k : Type) [Field k] [NumberField k] : Marks k :=
  (marks_exist (k := k) (fun w => pointAt w) finPlace_pointAt).choose

theorem tameMarks_emb (w : Site k) : (tameMarks k).emb w = pointAt w :=
  congrFun (marks_exist (k := k) (fun w => pointAt w) finPlace_pointAt).choose_spec.1 w

theorem tameMarks_detect {K : IntermediateField ℚ ℂ} [NumberField K]
    {h : Arch.number k ≤ K} [NeZero n] {s : Auxiliary.Setup h n}
    {w : Site k} (hw : w ∉ s.S) : DetectsInertia (tameMarks k) w :=
  (marks_exist (k := k) (fun w => pointAt w) finPlace_pointAt).choose_spec.2 w
    ((s.safe w hw).below h)

end QAInterp
#print axioms QAInterp.local_detector
#print axioms QAInterp.global_detector
#print axioms QAInterp.marks_exist
#print axioms QAInterp.tameMarks_detect
