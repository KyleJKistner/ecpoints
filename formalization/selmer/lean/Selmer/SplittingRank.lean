import Selmer.SplittingFibre
import Selmer.RowsClasses

/-!
# The residual rank equality on continuous cochains

The left radical of the pairing is computed by the local duality
and compact-support chase. On the right we test only compactly
supported classes and apply ordinary global duality. Thus independent
global classes spanning the degree-one fibre give the rank equality,
without a rank hypothesis on the fibre or a choice of a degree-two
basis.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Primitive Filter Bar Boundary RawFibre Subcomplex ContinuousFibre
open ResidualSplitting

variable {k W Γ S ι : Type*} [Field k] [StarRing k]
  [AddCommGroup W] [Module k W] [Group Γ]
  (A : Sites Γ S) (L : Γ →* Module.End k W)
  (N : Γ → Filter Γ) (M : ∀ v, A.D v → Filter (A.D v))
  (f : Translation.Form k W) (tr : A.Top k →ₗ[k] k)

/-- Nondegeneracy on ordinary global H¹ against compact-support H².
The local positive complex does not occur here. -/
def GlobalDuality : Prop :=
  ∀ x, LC₁ N x → d1 L x = 0 →
    (∀ (c : Γ → Γ → W) (h : AtOne A W), LC₂ N c → (∀ v, LC₁ (M v) (h v)) →
      d2 L c = 0 → (∀ v, d1 (L.comp (A.loc v)) (h v) =
        (fun g j => c (A.loc v g) (A.loc v j))) →
      tr (cup21 f L c x,fun v => cup11 f (L.comp (A.loc v)) (h v) (res A x v)) = 0) →
    ∃ w, d0 L w = x

variable {A L N M f tr} [TrivialStar k] (G : Diagram A L N M)
  {χ : Γ →* k}
  (good : ∀ v, (G.pos v).Good f (χ.comp (A.loc v)))
  (kill : Descends A χ tr N M)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (vanish : ∀ v, Erase (G.pos v))
  (tateDual : LocalDuality A L M f tr)
  (lag : Maximal A L M (plus G) f tr)
  (pt : CompactDuality A L N M f tr)
  (globalDual : GlobalDuality A L N M f tr)
  (b : (ι → k) →ₗ[k] G.X)
  (closed : ∀ a, G.differential₁ (b a) = 0)
  (basis : BasisTest G b)
  (indep : ∀ a w, d0 L w = (b a).val.1 → a = 0)

/-- Evaluation on the given representatives. -/
def block : LinearMap.ker G.differential₂ →ₗ[k] (ι → k) →ₗ[k] k := by
  let C := ((G.admissible _ _ good).evaluated kill sim G.stable).cups
  exact LinearMap.mk₂ k (fun z a => C.P z.val (b a))
    (fun x y u => by dsimp only; rw [Submodule.coe_add,map_add]; rfl)
    (fun r x u => C.pL r x.val (b u))
    (fun z x y => by dsimp only; rw [map_add,map_add])
    (fun r z a => by dsimp only; rw [map_smul,C.pR,star_trivial]; rfl)

include globalDual closed indep in
theorem block_right (a : ι → k) (ha : ∀ z, block G good kill sim b z a = 0) :
    a = 0 := by
  let x := b a
  have dx : d1 L x.val.1 = 0 := congrArg (fun y : G.Y => y.val.1) (closed a)
  suffices ∃ w, d0 L w = x.val.1 from indep a _ this.choose_spec
  apply globalDual _ ((G.mem_X _).mp x.property).1 dx
  intro c h hc hh dc dh
  let z : G.Y := ⟨(c,0,h),(G.mem_Y _).mpr ⟨hc,fun v => (G.pos v).u2.zero_mem,hh⟩⟩
  have dz : G.differential₂ z = 0 := by
    apply (G.criterion z).mpr
    refine Prod.ext dc (Prod.ext ?_ ?_)
    · funext v g j l
      simp [upper,z,d2]
    · funext v
      simp [upper,z,dh]
  have test : tr (left A f L (c,0,h) x.val) = 0 := ha ⟨z,dz⟩
  have e : left A f L (c,0,h) x.val = (cup21 f L c x.val.1,fun v =>
      cup11 f (L.comp (A.loc v)) (h v) (res A x.val.1 v)) := by
    refine Prod.ext rfl ?_
    funext v g j
    simp [left,res,cup20]
  rw [e] at test
  exact test


include closed basis vanish tateDual lag pt in
theorem block_left (z : LinearMap.ker G.differential₂) :
    (∀ a, block G good kill sim b z a = 0) ↔ ∃ u, G.differential₁ u = z.val := by
  let E := G.admissible _ _ good
  let C := (E.evaluated kill sim G.stable).cups
  have dz : G.differential₂ z.val = 0 := z.property
  constructor
  · intro hz
    apply radical E kill sim G.stable (diagram_shape G vanish) tateDual lag pt _
      ((G.criterion _).mp dz)
    intro x hx
    obtain ⟨w,a,rfl⟩ := basis.span x hx
    have zero : C.P z.val (G.differential₀ w) = 0 :=
      BarSymmetry.boundary (C := fun _ => G.Z)
        (E.inputs kill sim (stable := G.stable) G.criterion)
        (E.bottomInputs kill sim (low := G.low)) z.val dz w
    change C.P z.val (G.differential₀ w + b a) = 0
    rw [map_add,zero,zero_add]
    exact hz a
  · rintro ⟨u,hu⟩ a
    change C.P z.val (b a) = 0
    rw [← hu,C.chain,closed,map_zero]

include closed basis indep vanish tateDual lag pt globalDual good kill sim in
theorem ordinary_rank [Fintype ι] :
    Nonempty ((ι → k) ≃ₗ[k] ordinary G.differential₁ G.differential₂) :=
  ordinary_equiv_of_pairing (block G good kill sim b)
    (block_left G good kill sim vanish tateDual lag pt b closed basis)
    (block_right G good kill sim globalDual b closed indep)


section Integral

variable {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
  {L' : Γ →* Module.End E V} (F : Diagram A L' N M)
  {p : V →+ W} {ρ : E →+* k} [Finite E]
  {m : Ideal E} [m.IsMaximal] {n : ℕ}
  (hI : m ^ n = ⊥) (pos : ∀ v, (F.pos v).Terms)
  (ker : ∀ x, p x = 0 ↔ x ∈ m • (⊤ : Submodule E V))
  (surj : Function.Surjective p)
  (act : ∀ g x, p (L' g x) = L g (p x))
  (positives : ∀ v, PositiveTerms p m (F.pos v) (G.pos v))
  (low : ∀ v, LowTerms p (F.pos v) (G.pos v))
  (smul : ∀ a x, p (a • x) = ρ a • p x)
  (onto : Function.Surjective ρ) (residue : m = RingHom.ker ρ)
  [Fintype ι] [DecidableEq ι] (h : (ι → E) →ₗ[E] F.X)
  (cycle : ∀ x, F.differential₁ (h x) ∈ m • (⊤ : Submodule E F.Y))
  (test : BasisTest G (columns F G low h))
  (globalInd : ∀ a w, d0 L w = (columns F G low h a).val.1 → a = 0)

private def reduceCoord (ρ : E →+* k) : (ι → E) →+ (ι → k) where
  toFun x := ρ ∘ x
  map_zero' := funext fun _ => map_zero ρ
  map_add' x y := funext fun i => map_add ρ (x i) (y i)

omit [StarRing k] [TrivialStar k] [Fintype ι] [DecidableEq ι] [Finite E] in
private theorem reduction_onto (ρ : E →+* k) (onto : Function.Surjective ρ) :
    Function.Surjective (reduceCoord (ι := ι) ρ) := by
  intro y
  choose x hx using fun i => onto (y i)
  exact ⟨x,funext hx⟩

omit [StarRing k] [TrivialStar k] [Fintype ι] [DecidableEq ι] [m.IsMaximal] in
private theorem reduction_ker (ρ : E →+* k) (residue : m = RingHom.ker ρ) (x : ι → E) :
    reduceCoord ρ x = 0 ↔ x ∈ m • (⊤ : Submodule E (ι → E)) := by
  rw [ProjectiveTables.fun_mem m x,funext_iff]
  apply forall_congr'
  intro i
  change ρ (x i) = 0 ↔ x i ∈ m * (⊤ : Ideal E)
  rw [Ideal.mul_top,residue,RingHom.mem_ker]

include hI pos ker act smul onto cycle in
omit [StarRing k] [TrivialStar k] in
private theorem columns_closed (a : ι → k) :
    G.differential₁ (columns F G low h a) = 0 := by
  choose x hx using fun i => onto (a i)
  have eq : columns F G low h a = ⟨_,reduce_one F G low (h x)⟩ := by
    apply Subtype.ext
    rw [← show ρ ∘ x = a from funext hx]
    exact columns_apply F G low h smul x
  rw [eq]
  exact (reduce_cycle F G low hI pos ker act _).mpr (cycle _)


include good kill sim vanish tateDual lag pt globalDual hI pos ker surj act
  positives smul onto residue cycle test globalInd in
set_option maxHeartbeats 900000 in
/-- The rank parameter of Measured.construct_of_residual follows from
ordinary duality, the chosen basis in degree one, independence in the
global group, and the listed degreewise reduction conditions. -/
theorem diagram_rank :
    Nonempty (cohomology m F.differential₀ F.differential₁ ≃ₗ[E]
      cohomology m F.differential₁ F.differential₂) := by
  have first := classes F G low h smul hI pos ker act surj onto residue cycle test
  let C := compare_two F G surj act positives vanish hI pos ker low
  let c := columns F G low h
  have hc : ∀ a, G.differential₁ (c a) = 0 :=
    columns_closed G F hI pos ker act low smul onto h cycle
  letI : Finite (E ⧸ m) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m))
  exact rank_of_pairing first C (reduceCoord ρ) (reduction_onto ρ onto)
    (reduction_ker ρ residue) (block G good kill sim c)
    (block_left G good kill sim vanish tateDual lag pt c hc test)
    (block_right G good kill sim globalDual c hc globalInd)

end Integral
end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.block_left
#print axioms Selmer.ResidualRows.block_right
#print axioms Selmer.ResidualRows.ordinary_rank
#print axioms Selmer.ResidualRows.diagram_rank

