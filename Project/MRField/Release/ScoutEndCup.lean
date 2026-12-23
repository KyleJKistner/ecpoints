import MRChecks.Local

/-!
# Scalar cochains with two endomorphisms

The parameter acts separately on the two source modules. No action by
the ramified coefficient ring on the target is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace MRScout.EndCup
open MRChecks.Cochains MRChecks.Local

variable {G M N A V W C : Type} [Group G]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup C]
  [DistribMulAction G N] [DistribMulAction G W] [DistribMulAction G A]
  [DistribMulAction G C]

theorem corrected [DistribMulAction G M]
    (B : M →+ N →+ A) (b : V →+ W →+ C)
    (inj : V →+ M) (red : N →+ W) (incl : C →+ A)
    (he : ∀ (g : G) w, red (g • w) = g • red w)
    (he' : ∀ (g : G) u, incl (g • u) = g • incl u)
    (hpair : ∀ x y, B (inj x) y = incl (b x (red y)))
    (eqv : Equivariant G B) (δ : G → M) (z : G → N) (hz : Crossed z)
    (a : G → G → V) (c : G → G → C)
    (hd : ∀ g h, d1 δ g h = inj (a g h))
    (hc : ∀ g h k, d2 c g h k = b (a g h) ((g*h) • red (z k))) (g h k : G) :
    d2 (fun i j => cup B δ z i j - incl (c i j)) g h k = 0 := by
  have cp : d2 (fun i j => incl (c i j)) g h k = incl (d2 c g h k) := by
    simp only [d2,map_sub,map_add,he']
  rw [d2_sub,cp,d2_cup B eqv δ z hz,hd,hpair,he,hc,sub_self]

theorem local_error (B : M →+ N →+ A) (b : V →+ W →+ C)
    (left : M →+ V) (right : N →+ W) (incl : C →+ A)
    (he : ∀ (g : G) w, right (g • w) = g • right w)
    (he' : ∀ (g : G) u, incl (g • u) = g • incl u)
    (t : M →+ M) (s : N →+ N) (hs : ∀ (g : G) y, s (g • y) = g • s y)
    (hpair : ∀ x y, B (t x) (s y) = incl (b (left x) (right y)))
    (δ a z : G → M) (y q : G → N) (Y u : G → W)
    (hd : ∀ g, δ g = a g + t (z g))
    (hy : ∀ g, y g = s (q g))
    (hr : ∀ g, right (q g) = Y g + u g)
    (hfinite : IsBoundary (cup B a y))
    (hunram : IsBoundary (cup b (fun g => left (z g)) u)) :
    IsBoundary (fun g h => cup B δ y g h - incl (cup b (fun w => left (z w)) Y g h)) := by
  obtain ⟨f,hf⟩ := hfinite
  obtain ⟨l,hl⟩ := hunram
  refine ⟨fun g => f g + incl (l g),?_⟩
  intro g h
  have e : cup B δ y g h = cup B a y g h +
      incl (cup b (fun w => left (z w)) Y g h) +
      incl (cup b (fun w => left (z w)) u g h) := by
    unfold cup
    rw [hd,map_add,AddMonoidHom.add_apply,hy,← hs,hpair,he,hr,smul_add,map_add,map_add,add_assoc]
  dsimp only
  rw [e,hf,hl]
  simp only [d1,map_sub,map_add,smul_add,he']
  abel
end MRScout.EndCup
#print axioms MRScout.EndCup.corrected
#print axioms MRScout.EndCup.local_error
