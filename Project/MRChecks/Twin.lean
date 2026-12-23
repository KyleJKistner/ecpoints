import MRChecks.Scored

/-!
# Fixed generators and the common divided pairing at a pair of orders
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Twin
open MRChecks.Scored MRChecks.Power MRChecks.ReducedPair Module Submodule

variable {R : Type} [CommRing R] {p k colors : ℕ} [Fact p.Prime] {L : Type}

structure Coordinates (π : R) (red : R →+* ZMod p) (P : Type)
    [AddCommGroup P] [Module R P] where
  X : Type
  [add : AddCommGroup X]
  [module' : Module (ZMod p) X]
  r : P →+ X
  data : QuotientData π red r

attribute [instance] Coordinates.add Coordinates.module'

structure Pairing (p k colors : ℕ) [Fact p.Prime] (L : Type) where
  R : Type
  [ringR : CommRing R]
  [domain : IsDomain R]
  π : R
  nz : π ≠ 0
  red : R →+* ZMod p
  kernel : ∀ u, red u = 0 → ∃ z, u = π*z
  M : Type
  N : Type
  [ma : AddCommGroup M]
  [na : AddCommGroup N]
  [mr : Module R M]
  [nr : Module R N]
  B : M →ₗ[R] N →ₗ[R] R
  unit : ∃ x y, B x y = 1
  l : ℕ
  left : Side π l k colors L M
  right : Side π l k colors L N
  quotient : ∀ P : Submodule R M, multiples π l M ≤ P → Coordinates π red P

attribute [instance] Pairing.ringR Pairing.domain Pairing.ma Pairing.na Pairing.mr Pairing.nr

variable (D : Pairing p k colors L) (t : Table k L) (c : Fin colors) (B : Set (Fin k))

abbrev P := Scored.lattice D.left t c B
abbrev Q := Scored.lattice D.right t c B

structure Divided where
  X : Coordinates D.π D.red (P D t c B)
  y : Generators.Reduction (p := p) D.π (Q D t c B) (Dual (ZMod p) X.X)
  h : ℕ
  size : h ≤ 2*D.l
  F : (P D t c B) →ₗ[D.R] (Q D t c B) →ₗ[D.R] D.R
  eq : ∀ a b, D.B a.val b.val = D.π^h * F a b
  pairing : ∀ a b, y.val b (X.r a) = D.red (F a b)
  survives : ∃ b, y.val b ≠ 0

theorem divide (a : depth D.left t) (b : depth D.right t) :
    Nonempty (Divided D t c B) := by
  have hp := Scored.floor _ _ a c B
  have hq := Scored.floor _ _ b c B
  let X := D.quotient _ hp
  obtain ⟨h,F,bound,eq,u,v,nz⟩ := Scale.lattices D.π D.B D.red D.nz D.kernel
    D.unit _ _ D.l hp hq
  obtain ⟨y,ev⟩ := second D.π D.red X.r X.data F
  refine ⟨⟨X,y,h,bound,F,eq,ev,v,?_⟩⟩
  intro h
  apply nz
  rw [← ev,h]
  rfl

variable {D t c B} (W : Divided D t c B)

abbrev Flags := Finset (Fin k) → L → Set (W.X.X × Dual (ZMod p) W.X.X)

/-- Both recorded projections have the same flag on the same face. -/
structure Projections (W : Divided D t c B) where
  read : Flags W
  primal : ∀ H : Finset (Fin k), ↑H ⊆ B → ∀ l ∈ t H, ∀ u : P D t c B,
    u.val ∈ D.left.read c H l → ∃ b, (W.X.r u,b) ∈ read H l
  dual : ∀ H : Finset (Fin k), ↑H ⊆ B → ∀ l ∈ t H, ∀ v : Q D t c B,
    v.val ∈ D.right.read c H l → ∃ a, (a,W.y.val v) ∈ read H l

variable {W} (G : Projections W)

def space (I : Set (Fin k)) :=
  Submodule.span (ZMod p) {z | ∃ H : Finset (Fin k), ↑H = I ∧ ∃ a ∈ t H, z ∈ G.read H a}

def common (n : ℕ) := system (space G)
  (fun I J => n - (1 + (I ∪ J).ncard))

theorem generates (a : depth D.left t) (b : depth D.right t) (n : ℕ)
    {U V : Set (Fin k)} (leftIn : U ⊆ B) (rightIn : V ⊆ B)
    (left : score D.left t U = score D.left t B)
    (right : score D.right t V = score D.right t B) :
    Bipair.generates (common G n) U V := by
  refine Generators.both D.π _ U V (ReducedPair.first D.π D.red W.X.r W.X.data) W.y
    (Scored.generates _ _ a leftIn left c) (Scored.floor _ _ a c B)
    (Scored.generates _ _ b rightIn right c) (Scored.floor _ _ b c B)
    W.X.data.onto W.survives ?_ ?_
  · rintro u ⟨H,sub,l,hl,hu⟩
    obtain ⟨v,hv⟩ := G.primal H (sub.trans leftIn) l hl u hu
    refine ⟨H,sub,v,?_⟩
    change (W.X.r u,v) ∈ space G ↑H
    exact Submodule.subset_span ⟨H,rfl,l,hl,hv⟩
  · rintro v ⟨H,sub,l,hl,hv⟩
    obtain ⟨u,hu⟩ := G.dual H (sub.trans rightIn) l hl v hv
    refine ⟨H,sub,u,?_⟩
    change (u,W.y.val v) ∈ space G ↑H
    exact Submodule.subset_span ⟨H,rfl,l,hl,hu⟩

end MRChecks.Twin
#print axioms MRChecks.Twin.generates
