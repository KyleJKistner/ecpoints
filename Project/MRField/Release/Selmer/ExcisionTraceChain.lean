import MRField.Release.Selmer.ExcisionTraceArrow
import MRField.Release.Selmer.ScalarRealHomotopy

/-!
# Compact scalar cochains under arrows of diagrams

The pullback along a commutative square of continuous local and global
group homomorphisms preserves compact differentials in degrees two
and three, hence induces a map on the actual continuous compact H³.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Arrow
open Boundary Primitive Filter RawFibre ScalarRealization ScalarRealization.Compact

variable {Γ G S T R k : Type*} [Group Γ] [Group G] [CommRing R] [Field k]
    {A : Sites Γ S} {B : Sites G T} (s : Arrow A B)
    {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {M : G → Filter G} {P : ∀ v, B.D v → Filter (B.D v)}
    (hs : s.Continuous N O M P)

theorem top_cob (ξ : Γ →* R) (a : Γ → Γ → R) (b : ∀ v, A.D v → R) :
    s.top R (cob A ξ a b) = cob B (ξ.comp s.φ)
      (fun g h => a (s.φ g) (s.φ h)) (fun v g => b (s.j v) (s.r v g)) := by
  apply Prod.ext
  · funext g h i
    simp only [top,cob,Bar.s2,d₂,LinearMap.coe_mk,AddHom.coe_mk,MonoidHom.comp_apply,map_mul]
  · funext v g h
    simp only [top,cob,Bar.s1,Sites.restrict₂,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.sub_apply,MonoidHom.comp_apply,map_mul,s.square]

def index4 : Index4 B → Index4 A
  | .inl (g,h,i,j) => .inl (s.φ g,s.φ h,s.φ i,s.φ j)
  | .inr ⟨v,g,h,i⟩ => .inr ⟨s.j v,s.r v g,s.r v h,s.r v i⟩

theorem outgoing_top (ξ : Γ →* R) (z : A.Top R) :
    outgoing B (ξ.comp s.φ) (s.top R z) = fun x => outgoing A ξ z (s.index4 x) := by
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp only [top,index4,outgoing,Sum.elim_inl,Sum.elim_inr,d₃,d₂,LinearMap.coe_mk,AddHom.coe_mk,
      MonoidHom.comp_apply,map_mul,s.square]

include hs

theorem map_C {z : A.Top R} (hz : z ∈ C A R N O) : s.top R z ∈ C B R M P := by
  constructor
  · intro g h i
    obtain ⟨U,hU,V,hV,W,hW,e⟩ := hz.1 (s.φ g) (s.φ h) (s.φ i)
    exact ⟨s.φ ⁻¹' U,hs.glob g hU,s.φ ⁻¹' V,hs.glob h hV,s.φ ⁻¹' W,hs.glob i hW,
      fun x hx y hy t ht => e (s.φ x) hx (s.φ y) hy (s.φ t) ht⟩
  · intro v g h
    obtain ⟨U,hU,V,hV,e⟩ := hz.2 (s.j v) (s.r v g) (s.r v h)
    exact ⟨s.r v ⁻¹' U,hs.loc v g hU,s.r v ⁻¹' V,hs.loc v h hV,
      fun x hx y hy => e (s.r v x) hx (s.r v y) hy⟩

theorem map_Z {ξ : Γ →* R} {z : A.Top R} (hz : z ∈ Z A ξ N O) :
    s.top R z ∈ Z B (ξ.comp s.φ) M P := by
  obtain ⟨hc,he⟩ := (closed_iff ξ z).mp hz
  refine (closed_iff _ _).mpr ⟨s.map_C hs hc,?_⟩
  rw [s.outgoing_top,he]
  rfl

theorem map_B {ξ : Γ →* R} {z : A.Top R} (hz : z ∈ Compact.B A ξ N O) :
    s.top R z ∈ Compact.B B (ξ.comp s.φ) M P := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  rw [s.top_cob]
  refine ⟨_,_,?_,fun v g => (hs.loc v g).eventually (hb (s.j v) (s.r v g)),rfl⟩
  intro g h
  obtain ⟨U,hU,V,hV,e⟩ := ha (s.φ g) (s.φ h)
  exact ⟨s.φ ⁻¹' U,hs.glob g hU,s.φ ⁻¹' V,hs.glob h hV,
    fun x hx y hy => e (s.φ x) hx (s.φ y) hy⟩

theorem descends {ξ : Γ →* R} {t : B.Top R →ₗ[R] R}
    (ht : Subcomplex.Descends B (ξ.comp s.φ) t M P) :
    Subcomplex.Descends A ξ (t.comp (s.top R)) N O :=
  fun a b ha hb => zero_on_B ht (s.map_B hs ⟨a,b,ha,hb,rfl⟩)

def cycleMap (ξ : Γ →* R) : Z A ξ N O →ₗ[R] Z B (ξ.comp s.φ) M P :=
  ((s.top R).comp (Z A ξ N O).subtype).codRestrict _ fun z => s.map_Z hs z.property

def classMap (ξ : Γ →* R) :
    H3 A ξ N O →ₗ[R] H3 B (ξ.comp s.φ) M P :=
  Submodule.mapQ _ _ (s.cycleMap hs ξ) fun _ hz => s.map_B hs hz

theorem classMap_apply (ξ : Γ →* R) (z : Z A ξ N O) :
    s.classMap hs ξ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (s.cycleMap hs ξ z) := rfl

#print axioms map_B
#print axioms map_Z
#print axioms classMap

end Selmer.ExcisionTrace.Arrow
