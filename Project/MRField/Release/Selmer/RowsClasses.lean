import MRField.Release.Selmer.RowsInvariants

/-!
# Transferring degree-one representatives from the residue field

Reduce only the prescribed basis columns, then extend them over the
residue field. Linear independence and spanning are ordinary equations
in the field-valued fibre, modulo its actual degree-zero boundaries.
-/
set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace Selmer.ResidualRows
open Filter Bar Boundary RawFibre Subcomplex ContinuousFibre ResidualSplitting

variable {E k V W Γ S ι : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {A : Sites Γ S} {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A L N M) (G : Diagram A L₀ N M)
  {p : V →+ W} {ρ : E →+* k}
  (low : ∀ v, LowTerms p (F.pos v) (G.pos v))

/-- The two field basis conditions. Closedness of the given integral
representatives modulo the maximal ideal can be checked independently. -/
structure BasisTest (b : (ι → k) →ₗ[k] G.X) : Prop where
  indep : ∀ x z, b x = G.differential₀ z → x = 0
  span : ∀ y, G.differential₁ y = 0 → ∃ z x, y = G.differential₀ z + b x

variable [Fintype ι] [DecidableEq ι] (h : (ι → E) →ₗ[E] F.X)

def columns : (ι → k) →ₗ[k] G.X :=
  (Pi.basisFun k ι).constr k (fun i => ⟨_,reduce_one F G low (h (Pi.single i 1))⟩)

theorem column_apply (i : ι) : (columns F G low h (Pi.single i 1)).val =
    oneAdd A p (h (Pi.single i 1)).val := by
  rw [← Pi.basisFun_apply,columns,Basis.constr_basis]

variable (smul : ∀ a x, p (a • x) = ρ a • p x)

include smul in
theorem one_smul_map (A : Sites Γ S) (r : E) (x : One A V) :
    oneAdd A p (r • x) = ρ r • oneAdd A p x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext g; exact smul _ _
  · funext v g; exact smul _ _
  · funext v; exact smul _ _

private theorem vector_sum {R : Type*} [CommRing R] (x : ι → R) :
    x = ∑ i, x i • (Pi.single i (1 : R) : ι → R) := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]


include smul in
theorem columns_apply (x : ι → E) :
    (columns F G low h (ρ ∘ x)).val = oneAdd A p (h x).val := by
  change G.X.subtype (columns F G low h (ρ ∘ x)) = oneAdd A p (F.X.subtype (h x))
  conv_lhs => rw [vector_sum (ρ ∘ x)]
  conv_rhs => rw [vector_sum x]
  rw [map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul,one_smul_map smul A]
  exact congrArg (ρ (x i) • ·) (column_apply F G low h i)

variable [Finite E] {m : Ideal E} [m.IsMaximal] {n : ℕ}
  (hI : m ^ n = ⊥) (pos : ∀ v, (F.pos v).Terms)
  (ker : ∀ x, p x = 0 ↔ x ∈ m • (⊤ : Submodule E V))
  (act : ∀ g x, p (L g x) = L₀ g (p x))

include hI pos ker act in
theorem reduce_cycle (y : F.X) :
    G.differential₁ ⟨_,reduce_one F G low y⟩ = 0 ↔
      F.differential₁ y ∈ m • (⊤ : Submodule E F.Y) := by
  rw [← two_zero_iff F hI pos ker, restrict_val, diff_map A act]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩


variable (surj : Function.Surjective p) (onto : Function.Surjective ρ)
  (residue : m = RingHom.ker ρ)
  (cycle : ∀ x, F.differential₁ (h x) ∈ m • (⊤ : Submodule E F.Y))
  (basis : BasisTest G (columns F G low h))

include smul hI pos ker act surj onto residue cycle basis in
/-- A basis in the residue-field fibre gives the exact input required by
the low-degree splitting on the original modules. -/
theorem classes : Classes m F.differential₀ F.differential₁ h where
  cycle := cycle
  indep x z hx := by
    have e := (one_zero_iff F hI pos ker _).mpr hx
    change oneAdd A p ((h x).val - BarSymmetry.bottom A L z.val.1 z.val.2) = 0 at e
    rw [map_sub,sub_eq_zero,← columns_apply F G low h smul,bottom_map A act] at e
    have eq : ρ ∘ x = 0 := basis.indep _ ⟨_,reduce_bottom F G low z⟩ (Subtype.ext e)
    apply (ProjectiveTables.fun_mem m x).mpr
    intro i
    have hi : x i ∈ m := by rw [residue]; exact congrFun eq i
    have mem := Submodule.smul_mem_smul hi
      (Submodule.mem_top : (1 : E) ∈ (⊤ : Submodule E E))
    simpa using mem

  span y hy := by
    obtain ⟨z,u,e⟩ := basis.span _
      ((reduce_cycle F G low hI pos ker act y).mpr hy)
    obtain ⟨a,ha⟩ := lift_bottom F G low surj z
    choose x hx using fun i => onto (u i)
    have eq : ρ ∘ x = u := funext hx
    refine ⟨a,x,(one_zero_iff F hI pos ker _).mp ?_⟩
    change oneAdd A p (y.val - (BarSymmetry.bottom A L a.val.1 a.val.2 + (h x).val)) = 0
    rw [map_sub,map_add,sub_eq_zero,← columns_apply F G low h smul,eq,bottom_map A act,ha]
    exact congrArg Subtype.val e


open DualNumber TrivSqZeroExt Frobenius
open scoped Selmer.Pairing

section
variable {R Λ : Type*} [CommRing R] [Algebra k R] [Group Λ]
  [StarRing R] [StarRing k] [Module R V]
  {f : Translation.Form R V} {c : Cochain f Λ ι} {dir : Direction Λ R}
  {π : Γ →* Λ} {f₀ : Translation.Form k W}
  (red : JetReduction c π f₀ L₀)
  (D : Diagram A ((Jet.L c dir).comp π) N M)
  (H : Diagram A L₀ N M)
  (terms : ∀ v, LowTerms red.jet (D.pos v) (H.pos v))
  (j : (ι → R[ε]) →ₗ[R[ε]] D.X)
  [Finite R[ε]] {I : Ideal R[ε]} [I.IsMaximal]
  (nil : I ^ n = ⊥) (projective : ∀ v, (D.pos v).Terms)
  (linear : ∀ a x, red.p (a • x) = red.ρ a • red.p x)

omit [Fintype ι] [DecidableEq ι] [Finite R[ε]] in
theorem JetReduction.aug_surjective : Function.Surjective red.aug := by
  intro x
  exact ⟨inl (algebraMap k R x),red.ρ.commutes x⟩

include nil projective linear in
theorem jet_classes
    (closed : ∀ x, D.differential₁ (j x) ∈ I • (⊤ : Submodule R[ε] D.Y))
    (test : BasisTest H (columns D H terms j)) :
    Classes I D.differential₀ D.differential₁ j :=
  classes D H terms j (red.jet_smul linear) nil projective (red.jet_iff linear nil)
    (red.action dir) red.onto red.aug_surjective (red.maximal nil) closed test

include nil projective linear in
omit [Fintype ι] [DecidableEq ι] in
theorem jet_no_invariants
    (fixed : ∀ u, (∀ g, L₀ g u = u) → u = 0) (z : D.B)
    (dz : D.differential₀ z ∈ I • (⊤ : Submodule R[ε] D.X)) :
    z ∈ I • (⊤ : Submodule R[ε] D.B) :=
  no_invariants D nil projective (red.jet_iff linear nil) (red.action dir) fixed z dz

end

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.jet_classes
#print axioms Selmer.ResidualRows.jet_no_invariants
