import OAI.NumberTheory.ShaAV.Selmer.Infinite

/-!
# Functoriality of the all-places Selmer group in the abelian variety

Postcomposition with a group scheme morphism respects finite cocycles,
coboundaries and Kummer conditions, including restriction along any
chosen lift. These maps commute with the transition maps of the limit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory SAV
open scoped MonObj
variable {k : Type} [Field k] (A B : AbVar k)
  (f : A.sch ⟶ B.sch) [IsMonHom f] (K : Type) [Field K] [Algebra k K]
  (n : ℕ)

def point : A.Point K →+ B.Point K :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (Additive.toMul x ≫ f))
    (fun x y => MonObj.mul_comp (Additive.toMul x) (Additive.toMul y) f)

theorem map_point {L : Type} [Field L] [Algebra k L] (b : K →ₐ[k] L) (x : A.Point K) :
    point A B f L (A.map b x) = B.map b (point A B f K x) :=
  congrArg Additive.ofMul (Category.assoc (specMap b) (Additive.toMul x) f)

local notation "F₀" => point A B f (AlgebraicClosure K)

theorem act_point (σ : GK K) (x : A.Point (AlgebraicClosure K)) :
    (F₀) (A.act σ x) = B.act σ ((F₀) x) :=
  map_point A B f _ (galHom k σ) x

def cycle : A.Z K →+ B.Z K where
  toFun z := ⟨fun σ => (F₀) (z.val σ),z.property.1.comp (F₀),by
    intro σ τ
    beta_reduce
    rw [z.property.2,map_add,act_point]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (F₀))
  map_add' x y := Subtype.ext (funext fun σ => map_add (F₀) (x.val σ) (y.val σ))

theorem cycle_d (x : A.Point (AlgebraicClosure K)) :
    cycle A B f K (A.d K x) = B.d K ((F₀) x) := by
  refine Subtype.ext (funext fun σ => ?_)
  change (F₀) (A.act σ x - x) = B.act σ ((F₀) x) - (F₀) x
  rw [map_sub,act_point]

def finiteCycle : A.Zn K n →+ B.Zn K n :=
  ((cycle A B f K).comp (A.Zn K n).subtype).codRestrict _ (fun z => by
    change n • cycle A B f K z.val = 0
    rw [← map_nsmul,show n • z.val = 0 from z.property,map_zero])

def finiteClass : A.Hn K n →+ B.Hn K n :=
  QuotientAddGroup.map _ _ (finiteCycle A B f K n) (by
    rintro z ⟨P,hP,e⟩
    exact ⟨(F₀) P,by rw [← map_nsmul,hP,map_zero],
      (cycle_d A B f K P).symm.trans (congrArg (cycle A B f K) e)⟩)

theorem finiteClass_mk (z : A.Zn K n) :
    finiteClass A B f K n (A.mkHn K n z) = B.mkHn K n (finiteCycle A B f K n z) := rfl

theorem kummer {P : A.Point K} {x : A.Hn K n} (h : A.IsKummer K n P x) :
    B.IsKummer K n (point A B f K P) (finiteClass A B f K n x) := by
  obtain ⟨Q,hQ,z,e,rfl⟩ := h
  refine ⟨(F₀) Q,?_,finiteCycle A B f K n z,
    (cycle_d A B f K Q).symm.trans (congrArg (cycle A B f K) e),rfl⟩
  rw [← map_nsmul,hQ]
  exact map_point A B f K _ P


theorem finiteClass_res {L : Type} [Field L] [Algebra k L]
    (v : Lift k K L) (x : A.Hn K n) :
    B.resHn v n (finiteClass A B f K n x) = finiteClass A B f L n (A.resHn v n x) := by
  obtain ⟨z,rfl⟩ := A.mkHn_surjective K n x
  change B.mkHn L n (B.resZn v n (finiteCycle A B f K n z)) =
    B.mkHn L n (finiteCycle A B f L n (A.resZn v n z))
  exact congrArg (B.mkHn L n) (Subtype.ext (Subtype.ext (funext fun σ =>
    (map_point A B f _ v.top (z.val.val (v.res σ))).symm)))

theorem finiteClass_inc {m : ℕ} (h : n ∣ m) (x : A.Hn K n) :
    B.incHn K h (finiteClass A B f K n x) = finiteClass A B f K m (A.incHn K h x) := by
  obtain ⟨z,rfl⟩ := A.mkHn_surjective K n x
  rfl

variable [NumberField K]

theorem selmer {x : A.Hn K n} (hx : x ∈ A.Sel K n) :
    finiteClass A B f K n x ∈ B.Sel K n := by
  intro v
  obtain ⟨P,hP⟩ := hx v
  rw [finiteClass_res]
  exact ⟨_,kummer A B f v.Completion n hP⟩

def level : A.Sel K n →+ B.Sel K n :=
  ((finiteClass A B f K n).comp (A.Sel K n).subtype).codRestrict _
    (fun x => selmer A B f K n x.property)

variable (p : ℕ)

theorem level_transition {i j : ℕ} (h : i ≤ j) (x : A.Sel K (p ^ i)) :
    B.transition K p i j h (level A B f K (p ^ i) x) =
      level A B f K (p ^ j) (A.transition K p i j h x) :=
  Subtype.ext (finiteClass_inc A B f K _ (pow_dvd_pow p h) x.val)

def limit : A.SelInf K p →+ B.SelInf K p :=
  AddCommGroup.DirectLimit.lift _ (A.transition K p) _
    (fun i => (B.ofLevel K p i).comp (level A B f K (p ^ i)))
    (fun i j h x => by
      rw [AddMonoidHom.comp_apply,← level_transition,B.ofLevel_transition]
      rfl)

theorem limit_ofLevel (i : ℕ) (x : A.Sel K (p ^ i)) :
    limit A B f K p (A.ofLevel K p i x) = B.ofLevel K p i (level A B f K (p ^ i) x) := by
  exact AddCommGroup.DirectLimit.lift_of (f := A.transition K p) _
    (fun i => (B.ofLevel K p i).comp (level A B f K (p ^ i)))
    (fun i j h x => by
      rw [AddMonoidHom.comp_apply,← level_transition,B.ofLevel_transition]
      rfl) i x


theorem limit_id (x : A.SelInf K p) : limit A A (𝟙 _) K p x = x := by
  obtain ⟨i,y,rfl⟩ := A.exists_ofLevel K p x
  rw [limit_ofLevel]
  apply congrArg (A.ofLevel K p i)
  apply Subtype.ext
  change finiteClass A A (𝟙 _) K (p ^ i) y.val = y.val
  obtain ⟨z,hz⟩ := A.mkHn_surjective K _ y.val
  rw [←hz,finiteClass_mk]
  exact congrArg (A.mkHn K _) (Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg Additive.ofMul (Category.comp_id (Additive.toMul (z.val.val σ))))))

theorem limit_comp (C : AbVar k) (g : B.sch ⟶ C.sch) [IsMonHom g] (x : A.SelInf K p) :
    limit A C (f ≫ g) K p x = limit B C g K p (limit A B f K p x) := by
  obtain ⟨i,y,rfl⟩ := A.exists_ofLevel K p x
  rw [limit_ofLevel,limit_ofLevel,limit_ofLevel]
  apply congrArg (C.ofLevel K p i)
  apply Subtype.ext
  change finiteClass A C (f ≫ g) K (p ^ i) y.val =
    finiteClass B C g K _ (finiteClass A B f K _ y.val)
  obtain ⟨z,hz⟩ := A.mkHn_surjective K _ y.val
  rw [←hz,finiteClass_mk,finiteClass_mk,finiteClass_mk]
  exact congrArg (C.mkHn K _) (Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg Additive.ofMul (Category.assoc (Additive.toMul (z.val.val σ)) f g).symm)))


theorem limit_mul (g h : A.sch ⟶ B.sch) [IsMonHom g] [IsMonHom h]
    (he : h = f * g) (x : A.SelInf K p) :
    limit A B h K p x = limit A B f K p x + limit A B g K p x := by
  obtain ⟨i,y,rfl⟩ := A.exists_ofLevel K p x
  rw [limit_ofLevel,limit_ofLevel,limit_ofLevel,← map_add]
  apply congrArg (B.ofLevel K p i)
  apply Subtype.ext
  change finiteClass A B h K (p ^ i) y.val =
    finiteClass A B f K _ y.val + finiteClass A B g K _ y.val
  obtain ⟨z,hz⟩ := A.mkHn_surjective K _ y.val
  rw [←hz,finiteClass_mk,finiteClass_mk,finiteClass_mk,← map_add]
  exact congrArg (B.mkHn K _) (Subtype.ext (Subtype.ext (funext fun σ =>
    congrArg Additive.ofMul ((congrArg (Additive.toMul (z.val.val σ) ≫ ·) he).trans
      (MonObj.comp_mul (Additive.toMul (z.val.val σ)) f g)))))

theorem limit_congr (g : A.sch ⟶ B.sch) [IsMonHom g] (he : f = g) :
    limit A B f K p = limit A B g K p := by subst g; rfl

def limitEquiv (e : A.sch ≅ B.sch) [IsMonHom e.hom] [IsMonHom e.inv] :
    A.SelInf K p ≃+ B.SelInf K p where
  toFun := limit A B e.hom K p
  invFun := limit B A e.inv K p
  left_inv x := by
    rw [← limit_comp,limit_congr A A _ K p (𝟙 _) e.hom_inv_id]
    exact limit_id A K p x
  right_inv x := by
    rw [← limit_comp,limit_congr B B _ K p (𝟙 _) e.inv_hom_id]
    exact limit_id B K p x
  map_add' := map_add _

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.kummer
#print axioms ECPoints.Global.CyclotomicVariety.Push.limit
#print axioms ECPoints.Global.CyclotomicVariety.Push.limit_ofLevel
#print axioms ECPoints.Global.CyclotomicVariety.Push.limit_id
#print axioms ECPoints.Global.CyclotomicVariety.Push.limit_comp
#print axioms ECPoints.Global.CyclotomicVariety.Push.limit_mul
#print axioms ECPoints.Global.CyclotomicVariety.Push.limitEquiv
