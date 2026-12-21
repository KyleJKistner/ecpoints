import Bridge.PowerLocalSchedule

/-!
# Independence of the Selmer space from future conductor factors

Compare two schedules with the same seed, the same disclosed factors
and the same aggregate Frobenius records on the fixed set. The future
primes and degrees need not agree. The local character equality at each
fixed place follows from agreement on inertia and arithmetic Frobenius.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4200
namespace ECPoints.PowerLocal.Schedule
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge MarkedData
open scoped Classical ECPoints.Tate

variable {p : Nat.Primes} {d : ℕ} {α β : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  {ι : Type} [Fintype ι] [LinearOrder ι] (S : Schedule p d α ι) (U : Schedule p d β ι)
  {E : WeierstrassCurve ℚ} [E.IsElliptic] {B : Set Nat.Primes}
  (sel : S.Selection E B) (sel' : U.Selection E B) (odd : 3 ≤ p.val)

/-- The product of the recorded evaluations at q, excluding the seed. -/
def evaluation (q : Nat.Primes) : Multiplicative (ZMod (p.val^(d+1))) :=
  ∏ i, S.factor i (North.loc q (North.frob q))

theorem eval_frob (q : Nat.Primes) : α (North.loc q (North.frob q)) =
    S.seed (North.loc q (North.frob q)) * S.evaluation q := by
  refine (DFunLike.congr_fun S.total _).trans ?_
  rw [MonoidHom.mul_apply,MonoidHom.finsetProd_apply]
  rfl

include sel in
theorem inertia_fixed {q : Nat.Primes} (h : q ∈ B) (g : GLoc q) (hg : g ∈ inertia q) :
    α (North.loc q g) = S.seed (North.loc q g) :=
  S.off_schedule (by rintro ⟨i,rfl⟩; exact sel.outside i h) g hg

variable (seed : S.seed = U.seed)

include sel sel' seed in
theorem local_fixed {q : Nat.Primes} (h : q ∈ B) (eq : S.evaluation q = U.evaluation q) :
    α.comp (North.loc q) = β.comp (North.loc q) := by
  have fr : α (North.loc q (North.frob q)) = β (North.loc q (North.frob q)) := by
    rw [S.eval_frob,U.eval_frob,seed,eq]
  have inert (g : GLoc q) (hg : g ∈ inertia q) :
      α (North.loc q g) = β (North.loc q g) := by
    rw [S.inertia_fixed sel h g hg,U.inertia_fixed sel' h g hg,seed]
  apply MonoidHom.ext
  intro g
  let r := fun x : North.GQ => (α x,β x)
  have lc : IsLocallyConstant (r ∘ North.loc q) :=
    (S.constant.prodMk U.constant).comp_continuous (North.continuous_loc q)
  obtain ⟨n,i,hi,he⟩ := Curve.north_generates q g _
    ((IsLocallyConstant.iff_eventually_eq _).mp lc g)
  have ha : r (North.loc q (North.frob q ^ n * i)) = r (North.loc q g) := he
  change (r (North.loc q g)).1 = (r (North.loc q g)).2
  rw [← ha]
  dsimp only [r]
  rw [map_mul,map_pow,map_mul,map_mul,map_pow,map_pow,inert i hi,fr]

theorem degree_of_factor (i : ι) (h : S.factor i = U.factor i) : S.degree i = U.degree i := by
  apply Nat.pow_right_injective p.property.one_lt
  change p.val ^ S.degree i = p.val ^ U.degree i
  rw [← S.size,← U.size,← S.range_factor,← U.range_factor,h]

theorem place_of_factor (i : ι) (pos : 0 < S.degree i) (h : S.factor i = U.factor i) :
    S.place i = U.place i := by
  by_contra hn
  obtain ⟨g,hg,ne⟩ := S.selected_ramified i pos
  exact ne ((S.on_inertia i g hg).trans
    ((DFunLike.congr_fun h _).trans (U.supported i _ hn g hg)))

include seed in
theorem same_prior (i : ι) (factors : ∀ j < i, S.factor j = U.factor j) :
    S.prior i = U.prior i := by
  unfold prior portion
  rw [seed]
  exact congrArg (U.seed * ·)
    (Finset.prod_congr rfl fun j hj => factors j (Finset.mem_filter.mp hj).2)

include seed in
theorem same_decision (i : ι) (factors : ∀ j < i, S.factor j = U.factor j)
    (place : S.place i = U.place i) (degree : S.degree i = U.degree i) :
    S.decision i ↔ U.decision i := by
  unfold decision
  rw [S.same_prior U seed i factors,degree]
  exact (congrArg (fun q : Nat.Primes =>
    p.val ^ (d+1-U.degree i) ∣ (U.prior i (North.loc q (North.frob q))).toAdd.val) place).to_iff

include sel sel' odd seed in
/-- Even the current factor itself need not have been disclosed. -/
theorem same_line (i : ι) (factors : ∀ j < i, S.factor j = U.factor j)
    (place : S.place i = U.place i) (degree : S.degree i = U.degree i) :
    localSpace E p (S.place i) d α = localSpace E p (S.place i) d β := by
  have h := U.selected_line sel' odd i
  rw [← place,← propext (S.same_decision U seed i factors place degree)] at h
  exact (S.selected_line sel odd i).trans h.symm

variable {J : Set ι} (lower : IsLowerSet J)
  (disclosed : ∀ i ∈ J, S.factor i = U.factor i)

include sel seed lower disclosed in
theorem same_successes : S.successes J = U.successes J := by
  have hp (i : ι) (hi : i ∈ J) := S.place_of_factor U i (sel.positive i) (disclosed i hi)
  have hd (i : ι) (hi : i ∈ J) : S.decision i ↔ U.decision i :=
    S.same_decision U seed i (fun j hj => disclosed j (lower hj.le hi))
      (hp i hi) (S.degree_of_factor U i (disclosed i hi))
  ext q
  constructor
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨i,⟨hi,(hd i hi).mp h⟩,(hp i hi).symm⟩
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨i,⟨hi,(hd i hi).mpr h⟩,hp i hi⟩

include sel sel' odd seed lower disclosed in
theorem same_stage (records : ∀ q ∈ B, S.evaluation q = U.evaluation q) :
    stage E p d α (S.remaining J) = stage E p d β (U.remaining J) := by
  let γ := fun (q : Nat.Primes) (_ : q ∈ B) => α.comp (North.loc q)
  have agrees (q) (h : q ∈ B) : γ q h = β.comp (North.loc q) :=
    S.local_fixed U sel sel' seed h (records q h)
  rw [← S.history_stage sel odd γ (fun _ _ => rfl),← U.history_stage sel' odd γ agrees,
    S.same_successes U sel seed lower disclosed]

end ECPoints.PowerLocal.Schedule

#print axioms ECPoints.PowerLocal.Schedule.local_fixed
#print axioms ECPoints.PowerLocal.Schedule.same_line
#print axioms ECPoints.PowerLocal.Schedule.same_successes
#print axioms ECPoints.PowerLocal.Schedule.same_stage
