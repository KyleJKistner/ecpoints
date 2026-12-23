import MRField.Release.Selmer.ContinuousFibrePositive

/-!
# The actual continuous Selmer fibre in degrees zero to three

Each term is the product of continuous global cochains, a family of local
positive terms and the shifted continuous local cochains. The differential
is the restriction of the ordinary bar differential and restriction map.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre
open Filter Primitive Bar Boundary RawFibre Subcomplex

variable {E V G S : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group G]
  {A : Sites G S} {N : G → Filter G} {L : G →* Module.End E V}
  {O : ∀ v, A.D v → Filter (A.D v)}

/-- The local choices, with continuity of the groups and actions. -/
structure Diagram (A : Sites G S) (L : G →* Module.End E V)
    (N : G → Filter G) (O : ∀ v, A.D v → Filter (A.D v)) where
  mul : MulCont N
  local_mul : ∀ v, MulCont (O v)
  loc : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g))
  act : LC₁ N L
  pos : ∀ v, Positive (L.comp (A.loc v)) (O v)

namespace Diagram
variable (F : Diagram A L N O)

def B : Submodule E (V × (S → V)) :=
  (⊤ : Submodule E V).prod (Submodule.pi Set.univ (fun v => (F.pos v).u0))

def X : Submodule E (One A V) :=
  (c1 E V N).prod ((Submodule.pi Set.univ (fun v => (F.pos v).u1)).prod ⊤)

def Y : Submodule E (Two A V) :=
  (c2 E V N).prod ((Submodule.pi Set.univ (fun v => (F.pos v).u2)).prod
    (Submodule.pi Set.univ (fun v => c1 E V (O v))))

def Z : Submodule E (Three A V) :=
  (c3 E V N).prod ((Submodule.pi Set.univ (fun v => (F.pos v).u3)).prod
    (Submodule.pi Set.univ (fun v => c2 E V (O v))))

theorem mem_B (x : V × (S → V)) : x ∈ F.B ↔ ∀ v, x.2 v ∈ (F.pos v).u0 := by
  simp only [B,Submodule.mem_prod,Submodule.mem_pi,Submodule.mem_top,Set.mem_univ,true_implies,
    true_and]

theorem mem_X (x : One A V) :
    x ∈ F.X ↔ LC₁ N x.1 ∧ ∀ v, x.2.1 v ∈ (F.pos v).u1 := by
  simp only [X,Submodule.mem_prod,Submodule.mem_pi,Submodule.mem_top,Set.mem_univ,true_implies,
    and_true]
  rfl

theorem mem_Y (z : Two A V) :
    z ∈ F.Y ↔ LC₂ N z.1 ∧ (∀ v, z.2.1 v ∈ (F.pos v).u2) ∧ ∀ v, LC₁ (O v) (z.2.2 v) := by
  simp only [Y,Submodule.mem_prod,Submodule.mem_pi,Set.mem_univ,true_implies]
  rfl

theorem mem_Z (z : Three A V) :
    z ∈ F.Z ↔ LC₃ N z.1 ∧ (∀ v, z.2.1 v ∈ (F.pos v).u3) ∧ ∀ v, LC₂ (O v) (z.2.2 v) := by
  simp only [Z,Submodule.mem_prod,Submodule.mem_pi,Set.mem_univ,true_implies]
  rfl

include F in
theorem action (v : S) : LC₁ (O v) (L.comp (A.loc v)) :=
  fun g => (F.loc v g).eventually (F.act (A.loc v g))

include F in
theorem res1 {x : G → V} (hx : LC₁ N x) (v : S) : LC₁ (O v) (x ∘ A.loc v) :=
  fun g => (F.loc v g).eventually (hx (A.loc v g))

include F in
theorem res2 {z : G → G → V} (hz : LC₂ N z) (v : S) :
    LC₂ (O v) (fun g h => z (A.loc v g) (A.loc v h)) := by
  intro g h
  obtain ⟨U,hU,W,hW,huw⟩ := hz (A.loc v g) (A.loc v h)
  exact ⟨A.loc v ⁻¹' U,F.loc v g hU,A.loc v ⁻¹' W,F.loc v h hW,
    fun _ ha _ hb => huw _ ha _ hb⟩

theorem low (x : F.B) : BarSymmetry.bottom A L x.val.1 x.val.2 ∈ F.X :=
  (F.mem_X _).mpr ⟨d0_lc F.act _, fun v => (F.pos v).low _ ((F.mem_B _).mp x.property v)⟩

theorem stable (x : F.X) : diff A L x.val ∈ F.Y := by
  obtain ⟨hx,ha⟩ := (F.mem_X _).mp x.property
  refine (F.mem_Y _).mpr ⟨d1_lc F.mul F.act hx, fun v => (F.pos v).mid _ (ha v), ?_⟩
  intro v
  have u : x.val.1 ∘ A.loc v ∈ c1 E V (O v) := F.res1 hx v
  have a : x.val.2.1 v ∈ c1 E V (O v) := (F.pos v).lc1 _ (ha v)
  have w : d0 (L.comp (A.loc v)) (x.val.2.2 v) ∈ c1 E V (O v) :=
    d0_lc (F.action v) _
  exact (c1 E V (O v)).sub_mem ((c1 E V (O v)).sub_mem u a) w

theorem high (z : F.Y) : upper A L z.val ∈ F.Z := by
  obtain ⟨hz,ha,hc⟩ := (F.mem_Y _).mp z.property
  refine (F.mem_Z _).mpr ⟨d2_lc F.mul F.act hz,fun v => (F.pos v).high _ (ha v),?_⟩
  intro v
  have u : (fun g h => z.val.1 (A.loc v g) (A.loc v h)) ∈ c2 E V (O v) := F.res2 hz v
  have a : z.val.2.1 v ∈ c2 E V (O v) := (F.pos v).lc2 _ (ha v)
  have w : d1 (L.comp (A.loc v)) (z.val.2.2 v) ∈ c2 E V (O v) :=
    d1_lc (F.local_mul v) (F.action v) (hc v)
  exact (c2 E V (O v)).sub_mem ((c2 E V (O v)).sub_mem u a) w


abbrev differential₀ := restrict₀ A L F.X F.B F.low
abbrev differential₁ := Subcomplex.restrict A L F.X F.Y F.stable
abbrev differential₂ := restrict₂ A L F.Y F.Z F.high

theorem square₀ : F.differential₁ ∘ₗ F.differential₀ = 0 :=
  Subcomplex.square₀ A L F.X F.Y F.stable F.B F.low

theorem square₁ : F.differential₂ ∘ₗ F.differential₁ = 0 :=
  Subcomplex.square₁ A L F.X F.Y F.stable F.Z F.high

theorem criterion (z : F.Y) : F.differential₂ z = 0 ↔ upper A L z.val = 0 :=
  Subcomplex.exact_kernel A L F.Y F.Z F.high z

variable [StarRing E] (f : Translation.Form E V) (χ : G →* E)

theorem admissible (good : ∀ v, (F.pos v).Good f (χ.comp (A.loc v))) :
    Admissible A L F.X F.Y F.B f χ N O where
  mul := F.mul
  loc := F.loc
  act := F.act
  one := fun x => ((F.mem_X _).mp x.property).1
  plus := fun x v => (F.pos v).lc1 _ (((F.mem_X _).mp x.property).2 v)
  two := fun z => ((F.mem_Y _).mp z.property).1
  corr := fun z => ((F.mem_Y _).mp z.property).2.2
  sites := by
    intro v
    rcases good v with ⟨U,stable,iso,h0,h1,h2⟩ | ⟨h2,ex⟩
    · exact Or.inl ⟨U,stable,iso,fun x => h0 ((F.mem_B _).mp x.property v),
        fun x => h1 _ (((F.mem_X _).mp x.property).2 v),
        fun z => h2 _ (((F.mem_Y _).mp z.property).2.1 v)⟩
    · refine Or.inr ⟨?_, fun x y =>
        ex _ (((F.mem_X _).mp x.property).2 v) _ (((F.mem_X _).mp y.property).2 v)⟩
      intro z
      have hz := ((F.mem_Y _).mp z.property).2.1 v
      rw [h2] at hz
      exact (Submodule.mem_bot E).mp hz

end Diagram
end Selmer.ContinuousFibre

#print axioms Selmer.ContinuousFibre.Diagram.low
#print axioms Selmer.ContinuousFibre.Diagram.stable
#print axioms Selmer.ContinuousFibre.Diagram.high
#print axioms Selmer.ContinuousFibre.Diagram.admissible
#print axioms Selmer.ContinuousFibre.Diagram.criterion
