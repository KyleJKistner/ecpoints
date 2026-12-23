import MRField.Release.ScoutWeil

/-!
# Descending a complex morphism with a single Tate module

A field endomorphism of ℂ need not be surjective. Its restrictions
to the torsion groups are still surjective by the division lemma.
This avoids assuming that the restriction to automorphisms is enough.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace MRScout.OnePrime
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Filter Topology
attribute [local instance] MRScout.Analytic.exponential
local notation "ι" => Sp.pt (RingHom.id ℂ)
variable {p : ℕ} {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ}

theorem detect (hp : 1 < p) {v w : G.Lie s}
    (h : ∀ b : ℕ, G.exp s (((p^b : ℕ) : ℂ)⁻¹ • v) = G.exp s (((p^b : ℕ) : ℂ)⁻¹ • w)) :
    v = w := by
  obtain ⟨e,he,eq⟩ := AGp.exp_chart (0 : G.Lie s)
  have good (x : G.Lie s) : ∀ᶠ b : ℕ in atTop, ((p^b : ℕ) : ℂ)⁻¹ • x ∈ e.source := by
    have t : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    exact ((t.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).smul_const x).eventually
      (e.open_source.eventually_mem (by simpa))
  obtain ⟨b,hv,hw⟩ := ((good v).and (good w)).exists
  have ne : ((p^b : ℕ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.lt_trans Nat.zero_lt_one hp).ne'))
  have key := h b
  rw [← eq] at key
  exact smul_right_injective _ ne (e.injOn hv hw key)

variable {U : AGp (Sp ℂ)}
theorem ext_power (hu : U.AbVar) (hp : 1 < p) {f g : U ⟶ U}
    (h : ∀ (b : ℕ) (x : U.ratPt), (p^b) • x = 0 → f.pt ι x = g.pt ι x) : f = g := by
  have := hu.connected ι
  apply d_injective_of_connected ι
  refine LinearMap.ext_on (hu.span_lattice_complex ι) (fun {v} hv => detect hp (fun b => ?_))
  rw [← map_smul, ← map_smul, ← pt_exp, ← pt_exp]
  exact h b _ (Division.killed (pow_pos (Nat.lt_trans Nat.zero_lt_one hp) b) ⟨v,hv⟩)

variable {K : Type} [Field K] {A : AGp (Sp K)} {q : (Sp K).pt ℂ}

def phi (σ : Sp ℂ ⟶ Sp ℂ) : ℂ →+* ℂ := (σ.pt ι).toRingHom

lemma fixes {σ : Sp ℂ ⟶ Sp ℂ} (e : σ ≫ q.hom = q.hom) :
    q.map (phi σ) = q := by
  have he : q.hom.pt (σ.pt ι) = q := by
    rw [← Scheme.pt.pt_comp, e, q.pt_hom_id]
  have hi : (ι).map (phi σ) = σ.pt ι := by
    rw [Sp.pt_map, RingHom.comp_id, phi, Sp.pt_toRingHom]
  calc
    q.map (phi σ) = (q.hom.pt ι).map (phi σ) := by rw [q.pt_hom_id]
    _ = q := by rw [← Scheme.pt.pt_map, hi, he]

lemma twist_at (a : AGp.Cart q.hom U A) {σ : Sp ℂ ⟶ Sp ℂ} (e : σ ≫ q.hom = q.hom)
    (x : U.ratPt) :
    a.pt q.pt_hom_id ((a.twist σ e).liftRat x) =
      A.map (phi σ) (fixes e) (a.pt q.pt_hom_id x) := by
  apply AGp.pt.ext
  rw [AGp.val_map, AGp.Cart.pt_val, AGp.Cart.pt_val]
  let t := a.twist σ e
  calc
    _ = (t.alg.hom ≫ a.alg.hom).pt (t.liftRat x).val := by
      rw [show t.alg.hom ≫ a.alg.hom = a.alg.hom from a.twist_alg_hom σ e]
    _ = a.alg.hom.pt ((t.pt rfl (t.liftRat x)).val) := by rw [Scheme.pt.pt_comp]; rfl
    _ = _ := by rw [t.pt_liftRat rfl, AGp.val_ratMap, Scheme.pt.pt_map]; rfl

theorem descent (a : AGp.Cart q.hom U A) (hu : U.AbVar) (hp : 1 < p)
    (f : U ⟶ U)
    (h : ∀ (i : ℂ →+* ℂ) (hi : q.map i = q) (b : ℕ) (x y : U.ratPt),
      p^b • x = 0 → A.map i hi (a.pt q.pt_hom_id x) = a.pt q.pt_hom_id y →
      A.map i hi (a.pt q.pt_hom_id (f.pt ι x)) = a.pt q.pt_hom_id (f.pt ι y)) :
    ∃ g : A ⟶ A, a.Comm a f g := by
  have : CharZero K := q.toRingHom.charZero
  apply a.exists_comm_galois a
  intro σ e
  rw [AGp.Cart.comm_iff_liftMap]
  apply ext_power hu hp
  intro b x hx
  let t := a.twist σ e
  obtain ⟨y,hy⟩ := t.exists_liftRat_of_torsion _ (pow_pos (Nat.lt_trans Nat.zero_lt_one hp) b) hx
  rw [ratMap_id] at hy
  subst x
  have hz : p^b • y = 0 := t.liftRat_injective (by rw [map_nsmul,hx,map_zero])
  apply (a.pt q.pt_hom_id).injective
  have key := h (phi σ) (fixes e) b y _ hz (twist_at a e y).symm
  rw [← twist_at a e] at key
  rw [t.liftMap_pt_liftRat]
  exact key

end MRScout.OnePrime
#print axioms MRScout.OnePrime.detect
#print axioms MRScout.OnePrime.ext_power
#print axioms MRScout.OnePrime.twist_at
#print axioms MRScout.OnePrime.descent
