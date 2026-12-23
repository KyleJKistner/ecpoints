import MRField.Release.ScoutWeil

/-!
# A one-way Tate comparison suffices

Require convergence of integer period representatives for the Galois
translates of division points. Surjectivity gives such representatives
at every level. If the matrix of a lattice map commutes with the proposed
Galois matrix, the two resulting sequences have equal p-adic limits.
Reading at finite precision then proves commutation on actual torsion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5800
namespace MRScout.Digits
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Filter Topology
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Periods
open scoped OAI.NumberTheory.Transcendence.MumfordTate
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
local notation "sK" => Sp.pt (algebraMap K ℂ)

abbrev L (A : SAV.AbVar K) := (group A).lattice sK
variable (ℓ : Nat.Primes)
def read (A : SAV.AbVar K) (b : ℕ) : L A →+ A.Point (AlgebraicClosure K) :=
  torsionMap A (pow_pos ℓ.property.pos b)

def row (g : GK K) (v : L A) (z : ℕ → L A) : Prop :=
  ∀ b, A.act (absolute K g) (read ℓ A b v) = read ℓ A b (z b)

theorem exists_row (g : GK K) (v : L A) : ∃ z, row ℓ g v z := by
  have h (b : ℕ) : ∃ w, A.act (absolute K g) (read ℓ A b v) = read ℓ A b w := by
    have hp : 0 < (ℓ : ℕ)^b := pow_pos ℓ.property.pos _
    have hv : (ℓ : ℕ)^b • read ℓ A b v = 0 :=
      (exact_right A hp _).mpr ⟨v,rfl⟩
    obtain ⟨w,e⟩ := (exact_right A hp (A.act (absolute K g) (read ℓ A b v))).mp
      (by rw [← map_nsmul,hv,map_zero])
    exact ⟨w,e.symm⟩
  choose z hz using h
  exact ⟨z,hz⟩

theorem lower (b j : ℕ) (v : L A) :
    (ℓ : ℕ)^j • read ℓ A (j+b) v = read ℓ A b v := by
  unfold read
  simp only [pow_add]
  exact transition A _ (pow_pos ℓ.property.pos j) v

variable {ℓ}
theorem stable {g : GK K} {z : ℕ → L A} {v : L A} (h : row ℓ g v z)
    {b i : ℕ} (le : b ≤ i) :
    read ℓ A b (z i) = A.act (absolute K g) (read ℓ A b v) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [← lower ℓ b j (z _),← h,← map_nsmul,lower]

variable (ℓ)
def digits (e : (n → ℤ) ≃ₗ[ℤ] L A) (x : L A) : n → ℚ_[ℓ] :=
  fun i => e.symm x i

def Reads (X : Sys K n) (e : (n → ℤ) ≃ₗ[ℤ] L A) : Prop :=
  ∀ (g : GK K) (v : L A) (z : ℕ → L A), row ℓ g v z →
    Tendsto (fun i => digits ℓ e (z i)) atTop
      (𝓝 ((X.rhoAdic ℓ g).val *ᵥ digits ℓ e v))

omit [DecidableEq n] in
theorem eventual (e : (n → ℤ) ≃ₗ[ℤ] L A) (x y : ℕ → L A)
    {u} (hx : Tendsto (fun i => digits ℓ e (x i)) atTop (𝓝 u))
    (hy : Tendsto (fun i => digits ℓ e (y i)) atTop (𝓝 u)) (b : ℕ) :
    ∀ᶠ i in atTop, read ℓ A b (x i) = read ℓ A b (y i) := by
  have h (j : n) : ∀ᶠ i in atTop, ((ℓ : ℕ) : ℤ)^b ∣ (e.symm (x i - y i) j) := by
    have ht : Tendsto (fun i => ‖((e.symm (x i - y i) j : ℤ) : ℚ_[ℓ])‖)
        atTop (𝓝 0) := by
      simpa [digits] using ((tendsto_pi_nhds.mp hx j).sub (tendsto_pi_nhds.mp hy j)).norm
    have hp : 0 < ((ℓ : ℕ) : ℝ) ^ (-(b : ℤ)) := zpow_pos (by exact_mod_cast ℓ.property.pos) _
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with i hi
    exact (Padic.norm_int_le_pow_iff_dvd _ _).mp hi.le
  filter_upwards [eventually_all.mpr h] with i hi
  choose t he using hi
  rw [← sub_eq_zero,← map_sub]
  apply (exact_left A (pow_pos ℓ.property.pos b) _).mpr
  refine ⟨e t,e.symm.injective ?_⟩
  rw [map_nsmul,LinearEquiv.symm_apply_apply]
  funext j
  simpa [nsmul_eq_mul] using he j

variable {ℓ} {e : (n → ℤ) ≃ₗ[ℤ] L A}

theorem intertwine (h : Reads ℓ X e) (g : GK K) (T : L A →+ L A)
    (R : Matrix n n ℚ_[ℓ]) (hR : ∀ v, digits ℓ e (T v) = R *ᵥ digits ℓ e v)
    (comm : R * (X.rhoAdic ℓ g).val = (X.rhoAdic ℓ g).val * R)
    (b : ℕ) (v w : L A) (eq : A.act (absolute K g) (read ℓ A b v) = read ℓ A b w) :
    A.act (absolute K g) (read ℓ A b (T v)) = read ℓ A b (T w) := by
  have st (x y) (he : read ℓ A b x = read ℓ A b y) :
      read ℓ A b (T x) = read ℓ A b (T y) := by
    have hp : 0 < (ℓ : ℕ)^b := pow_pos ℓ.property.pos _
    rw [← sub_eq_zero,← map_sub] at he
    obtain ⟨u,hu⟩ := (exact_left A hp _).mp he
    rw [← sub_eq_zero,← map_sub,← T.map_sub,hu,map_nsmul]
    exact (exact_left A hp _).mpr ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := exists_row ℓ g v
  obtain ⟨t,ht⟩ := exists_row ℓ g (T v)
  have hT : Tendsto (fun i => digits ℓ e (T (z i))) atTop
      (𝓝 ((X.rhoAdic ℓ g).val *ᵥ digits ℓ e (T v))) := by
    simp_rw [hR, mulVec_mulVec, ← comm, ← mulVec_mulVec]
    exact (R.mulVecLin.continuous_of_finiteDimensional.tendsto _).comp (h g v z hz)
  obtain ⟨i,hi,hj⟩ := ((eventually_ge_atTop b).and
    (eventual ℓ e t (fun j => T (z j)) (h g (T v) t ht) hT b)).exists
  exact (stable ht hi).symm.trans (hj.trans (st _ _ ((stable hz hi).trans eq)))

end MRScout.Digits
#print axioms MRScout.Digits.exists_row
#print axioms MRScout.Digits.stable
#print axioms MRScout.Digits.eventual
#print axioms MRScout.Digits.intertwine
