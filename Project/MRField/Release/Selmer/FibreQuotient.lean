import MRField.Release.Selmer.ProjectiveTablesFibre

/-!
# Quotient coefficients on the continuous Selmer fibre

The maps below apply the coefficient quotient entry by entry to the actual
fibre cochains. Surjectivity uses continuous lifts of unrestricted cochains
and the stated lifts inside each local positive term. The kernels are computed
in the fibre modules themselves, including the positive summands.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.FibreQuotient
open Boundary ContinuousFibre ProjectiveTables Bar

variable {B S V W Γ ι : Type*} [CommRing B] [CommRing S]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  [Group Γ] {L : Γ →* Module.End B V} {L' : Γ →* Module.End S W}
  {N : Γ → Filter Γ} {A : Sites Γ ι} {O : ∀ v, A.D v → Filter (A.D v)}

/-- Local coefficient change through degree two. The reverse kernel inclusions
follow from semilinearity. -/
structure PositiveTerms (P : Positive L N) (Q : Positive L' N)
    (I : Ideal B) (p : V →+ W) : Prop where
  reduce₀ : ∀ x ∈ P.u0, p x ∈ Q.u0
  lift₀ : ∀ x ∈ Q.u0, ∃ a ∈ P.u0, p a = x
  kernel₀ : ∀ x : P.u0, p x.val = 0 → x ∈ I • (⊤ : Submodule B P.u0)
  reduce₁ : ∀ x ∈ P.u1, (fun g => p (x g)) ∈ Q.u1
  lift₁ : ∀ x ∈ Q.u1, ∃ a ∈ P.u1, ∀ g, p (a g) = x g
  kernel₁ : ∀ x : P.u1, (∀ g, p (x.val g) = 0) → x ∈ I • (⊤ : Submodule B P.u1)
  reduce₂ : ∀ z ∈ P.u2, (fun g h => p (z g h)) ∈ Q.u2
  lift₂ : ∀ z ∈ Q.u2, ∃ a ∈ P.u2, ∀ g h, p (a g h) = z g h
  kernel₂ : ∀ z : P.u2, (∀ g h, p (z.val g h) = 0) → z ∈ I • (⊤ : Submodule B P.u2)

/-- A coefficient quotient and the changes of the positive local conditions. -/
structure Data (F : Diagram A L N O) (G : Diagram A L' N O)
    (φ : B →+* S) (p : V →+ W) : Prop where
  ring_surjective : Function.Surjective φ
  surjective : Function.Surjective p
  smul : ∀ r x, p (r • x) = φ r • p x
  act : ∀ g x, p (L g x) = L' g (p x)
  kernel : ∀ x, p x = 0 → x ∈ RingHom.ker φ • (⊤ : Submodule B V)
  pos : ∀ v, PositiveTerms (F.pos v) (G.pos v) (RingHom.ker φ) p

variable {φ : B →+* S} {p : V →+ W}

theorem kill_smul (p : V →+ W) (compat : ∀ r x, p (r • x) = φ r • p x)
    {x : V} (hx : x ∈ RingHom.ker φ • (⊤ : Submodule B V)) : p x = 0 := by
  refine Submodule.smul_induction_on (p := fun y => p y = 0) hx ?_ ?_
  · intro r hr y _
    rw [compat, RingHom.mem_ker.mp hr, zero_smul]
  · intro y z hy hz
    rw [map_add,hy,hz,zero_add]

namespace Data
variable {F : Diagram A L N O} {G : Diagram A L' N O} (D : Data F G φ p)

def zero : F.B →+ G.B where
  toFun x := ⟨(p x.val.1,fun v => p (x.val.2 v)), (G.mem_B _).mpr
    fun v => (D.pos v).reduce₀ _ ((F.mem_B _).mp x.property v)⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero p) (funext fun _ => map_zero p))
  map_add' _ _ := Subtype.ext (Prod.ext (map_add p _ _) (funext fun _ => map_add p _ _))

def one : F.X →+ G.X where
  toFun x := ⟨(fun g => p (x.val.1 g), fun v g => p (x.val.2.1 v g),
    fun v => p (x.val.2.2 v)), by
      obtain ⟨hx,hu⟩ := (F.mem_X _).mp x.property
      exact (G.mem_X _).mpr ⟨fun g => (hx g).mono fun _ e => congrArg p e,
        fun v => (D.pos v).reduce₁ _ (hu v)⟩⟩
  map_zero' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g; exact map_zero p
    · funext v g; exact map_zero p
    · funext v; exact map_zero p
  map_add' _ _ := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g; exact map_add p _ _
    · funext v g; exact map_add p _ _
    · funext v; exact map_add p _ _

def two : F.Y →+ G.Y where
  toFun z := ⟨(fun g h => p (z.val.1 g h), fun v g h => p (z.val.2.1 v g h),
    fun v g => p (z.val.2.2 v g)), by
      obtain ⟨hz,hu,hc⟩ := (F.mem_Y _).mp z.property
      refine (G.mem_Y _).mpr ⟨?_,fun v => (D.pos v).reduce₂ _ (hu v),?_⟩
      · intro g h
        obtain ⟨U,hU,T,hT,e⟩ := hz g h
        exact ⟨U,hU,T,hT,fun a ha b hb => congrArg p (e a ha b hb)⟩
      · exact fun v g => (hc v g).mono fun _ e => congrArg p e⟩
  map_zero' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g h; exact map_zero p
    · funext v g h; exact map_zero p
    · funext v g; exact map_zero p
  map_add' _ _ := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g h; exact map_add p _ _
    · funext v g h; exact map_add p _ _
    · funext v g; exact map_add p _ _

theorem zero_smul (r : B) (x : F.B) : D.zero (r • x) = φ r • D.zero x :=
  Subtype.ext (Prod.ext (D.smul r _) (funext fun _ => D.smul r _))

theorem one_smul (r : B) (x : F.X) : D.one (r • x) = φ r • D.one x := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g; exact D.smul r _
  · funext v g; exact D.smul r _
  · funext v; exact D.smul r _

theorem two_smul (r : B) (z : F.Y) : D.two (r • z) = φ r • D.two z := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g h; exact D.smul r _
  · funext v g h; exact D.smul r _
  · funext v g; exact D.smul r _

theorem zero_surjective : Function.Surjective D.zero := by
  intro x
  obtain ⟨a,ea⟩ := D.surjective x.val.1
  choose b hb eb using fun v => (D.pos v).lift₀ _ ((G.mem_B _).mp x.property v)
  exact ⟨⟨(a,b),(F.mem_B _).mpr hb⟩,Subtype.ext (Prod.ext ea (funext eb))⟩

theorem one_surjective : Function.Surjective D.one := by
  intro x
  obtain ⟨hx,hu⟩ := (G.mem_X _).mp x.property
  obtain ⟨a,ha,ea⟩ := c1_lift D.surjective hx
  choose b hb eb using fun v => (D.pos v).lift₁ _ (hu v)
  choose c ec using fun v => D.surjective (x.val.2.2 v)
  exact ⟨⟨(a,b,c),(F.mem_X _).mpr ⟨ha,hb⟩⟩,Subtype.ext (Prod.ext (funext ea)
    (Prod.ext (funext fun v => funext (eb v)) (funext ec)))⟩

theorem two_surjective : Function.Surjective D.two := by
  intro z
  obtain ⟨hz,hu,hc⟩ := (G.mem_Y _).mp z.property
  obtain ⟨a,ha,ea⟩ := c2_lift D.surjective hz
  choose b hb eb using fun v => (D.pos v).lift₂ _ (hu v)
  choose c hc' ec using fun v => c1_lift D.surjective (hc v)
  exact ⟨⟨(a,b,c),(F.mem_Y _).mpr ⟨ha,hb,hc'⟩⟩,Subtype.ext
    (Prod.ext (funext fun g => funext (ea g))
      (Prod.ext (funext fun v => funext fun g => funext (eb v g))
        (funext fun v => funext (ec v))))⟩

theorem comm₀ (x : F.B) : D.one (F.differential₀ x) = G.differential₀ (D.zero x) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g
    change p (L g x.val.1 - x.val.1) = L' g (p x.val.1) - p x.val.1
    rw [map_sub,D.act]
  · funext v g
    change p (L (A.loc v g) (x.val.2 v) - x.val.2 v) =
      L' (A.loc v g) (p (x.val.2 v)) - p (x.val.2 v)
    rw [map_sub,D.act]
  · funext v; exact map_sub p _ _

theorem comm₁ (x : F.X) : D.two (F.differential₁ x) = G.differential₁ (D.one x) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g h
    change p (d1 L x.val.1 g h) = d1 L' (fun i => p (x.val.1 i)) g h
    simp only [d1,map_add,map_sub,D.act]
  · funext v g h
    change p (d1 (L.comp (A.loc v)) (x.val.2.1 v) g h) =
      d1 (L'.comp (A.loc v)) (fun i => p (x.val.2.1 v i)) g h
    simp only [d1,MonoidHom.comp_apply,map_add,map_sub,D.act]
  · funext v g
    change p (x.val.1 (A.loc v g) - x.val.2.1 v g - d0 (L.comp (A.loc v)) (x.val.2.2 v) g) =
      p (x.val.1 (A.loc v g)) - p (x.val.2.1 v g) - d0 (L'.comp (A.loc v)) (p (x.val.2.2 v)) g
    simp only [d0,MonoidHom.comp_apply,map_sub,D.act]

variable [Finite B]

theorem zero_kernel (x : F.B) :
    D.zero x = 0 ↔ x ∈ RingHom.ker φ • (⊤ : Submodule B F.B) := by
  refine ⟨fun h => ?_,kill_smul D.zero D.zero_smul⟩
  refine (b_mem _ x).mpr ⟨?_,?_⟩
  · exact D.kernel _ (congrArg (fun t : G.B => t.val.1) h)
  · exact fun v => (D.pos v).kernel₀ _ (congrArg (fun t : G.B => t.val.2 v) h)

theorem one_kernel (x : F.X) :
    D.one x = 0 ↔ x ∈ RingHom.ker φ • (⊤ : Submodule B F.X) := by
  refine ⟨fun h => ?_,kill_smul D.one D.one_smul⟩
  refine (x_mem _ x).mpr ⟨?_,?_,?_⟩
  · exact fun g => D.kernel _ (congrArg (fun t : G.X => t.val.1 g) h)
  · exact fun v => (D.pos v).kernel₁ _ (fun g =>
      congrArg (fun t : G.X => t.val.2.1 v g) h)
  · exact fun v => D.kernel _ (congrArg (fun t : G.X => t.val.2.2 v) h)

theorem two_kernel (z : F.Y) :
    D.two z = 0 ↔ z ∈ RingHom.ker φ • (⊤ : Submodule B F.Y) := by
  refine ⟨fun h => ?_,kill_smul D.two D.two_smul⟩
  refine (y_mem _ z).mpr ⟨?_,?_,?_⟩
  · exact fun g j => D.kernel _ (congrArg (fun t : G.Y => t.val.1 g j) h)
  · exact fun v => (D.pos v).kernel₂ _ (fun g j =>
      congrArg (fun t : G.Y => t.val.2.1 v g j) h)
  · exact fun v g => D.kernel _ (congrArg (fun t : G.Y => t.val.2.2 v g) h)

end Data
end Selmer.FibreQuotient

#print axioms Selmer.FibreQuotient.Data.zero_smul
#print axioms Selmer.FibreQuotient.Data.one_smul
#print axioms Selmer.FibreQuotient.Data.two_smul
#print axioms Selmer.FibreQuotient.Data.zero_surjective
#print axioms Selmer.FibreQuotient.Data.one_surjective
#print axioms Selmer.FibreQuotient.Data.two_surjective
#print axioms Selmer.FibreQuotient.Data.comm₀
#print axioms Selmer.FibreQuotient.Data.comm₁
#print axioms Selmer.FibreQuotient.Data.zero_kernel
#print axioms Selmer.FibreQuotient.Data.one_kernel
#print axioms Selmer.FibreQuotient.Data.two_kernel
