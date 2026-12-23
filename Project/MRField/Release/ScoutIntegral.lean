import MRField.Release.ScoutOnePrime

/-!
# Use the geometric Galois action, without de Rham coordinates

For a fixed prime, lifting a Lie map through the exponential and descending
it only requires its integer matrix to commute with torsion at that prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 1150
namespace MRScout.OnePrime
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open MRScout.Abelian MRScout.Fields MRScout.Periods
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.morphisms
local notation "ι" => Sp.pt (RingHom.id ℂ)

theorem lift_aux {K : Type} [Field K] {A : AGp (Sp K)} {q : (Sp K).pt ℂ}
    {U : AGp (Sp ℂ)} (a : AGp.Cart q.hom U A) (hU : U.AbVar) (ha : A.AbVar) {p : ℕ} (hp : 1 < p)
    (L : A.Lie q →ₗ[ℂ] A.Lie q) (t : A.lattice q → A.lattice q)
    (ht : ∀ v, L v.val = (t v).val)
    (comm : ∀ (i : ℂ →+* ℂ) (hi : q.map i = q) (b : ℕ) (v w : A.lattice q),
      A.map i hi (divide (p^b) v) = divide (p^b) w →
      A.map i hi (divide (p^b) (t v)) = divide (p^b) (t w)) :
    ∃ f : A ⟶ A, f.d q = L := by
  have e := q.pt_hom_id
  have maps (v : A.Lie q) (hv : v ∈ A.lattice q) : L v ∈ A.lattice q :=
    by
      have eq : L v = (t ⟨v,hv⟩).val := ht ⟨v,hv⟩
      rw [eq]
      exact (t ⟨v,hv⟩).property
  obtain ⟨f,hf⟩ := HomTheory.full hU hU
    ((a.d e).symm.toLinearMap ∘ₗ L ∘ₗ (a.d e).toLinearMap)
    (fun v hv => (a.symm_d_mem_lattice e _).mpr (maps _ ((a.d_mem_lattice e v).mpr hv)))
  have df (v) : a.d e (f.d ι v) = L (a.d e v) := by simp [hf]
  have read {n : ℕ} {v : A.lattice q} {x} (hx : a.pt e x = divide n v) :
      a.pt e (f.pt ι x) = divide n (t v) := by
    rw [← (a.pt e).symm_apply_apply x,hx,divide,Cart.symm_pt_exp,pt_exp,Cart.pt_exp,
      df, LinearEquiv.apply_symm_apply,map_smul,ht,divide]
  suffices ok : ∃ g, a.Comm a f g by
    obtain ⟨g,hg⟩ := ok
    refine ⟨g, LinearMap.ext fun v => ?_⟩
    obtain ⟨w,rfl⟩ := (a.d e).surjective v
    rw [← hg.d, df]
  apply descent a hU hp f
  intro i hi b x y hx hy
  have pos : 0 < p^b := pow_pos (by omega) _
  obtain ⟨v,ev⟩ := Division.torsion ha.toGood pos (x := a.pt e x)
    (by rw [← map_nsmul,hx,map_zero])
  obtain ⟨w,ew⟩ := Division.torsion ha.toGood pos (x := a.pt e y)
    (by rw [← hy, ← map_nsmul,← map_nsmul,hx,map_zero,map_zero])
  rw [read ev.symm,read ew.symm]
  exact comm i hi b v w (by rw [ev,ew];exact hy)

theorem lift {K : Type} [Field K] {A : AGp (Sp K)} {q : (Sp K).pt ℂ}
    (ha : A.AbVar) {p : ℕ} (hp : 1 < p)
    (L : A.Lie q →ₗ[ℂ] A.Lie q) (t : A.lattice q → A.lattice q)
    (ht : ∀ v, L v.val = (t v).val)
    (comm : ∀ (i : ℂ →+* ℂ) (hi : q.map i = q) (b : ℕ) (v w : A.lattice q),
      A.map i hi (divide (p^b) v) = divide (p^b) w →
      A.map i hi (divide (p^b) (t v)) = divide (p^b) (t w)) :
    ∃ f : A ⟶ A, f.d q = L := by
  exact lift_aux (A.cart q.hom) (ha.baseChange q.hom) ha hp L t ht comm

end MRScout.OnePrime
#print axioms MRScout.OnePrime.lift
