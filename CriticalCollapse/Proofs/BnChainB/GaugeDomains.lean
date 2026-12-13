module

public import CriticalCollapse.Proofs.BnChainB.Gauge
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull Geom

/-- Graph node BN-11(i)-(ii), exact occupied polygon
. Applying the same increasing gauge to
both null coordinates gives precisely the stated closed polygon. -/
theorem bn11_polygon_image {a b c d e : ℝ} {G Gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d)) (he : e ∈ Icc a b) :
    (fun p : ℝ × ℝ => (G p.1,G p.2)) '' kM a e b = kM c (G e) d := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hq1 : q.1 ∈ Icc a b := ⟨hq.1,hq.2.1.trans he.2⟩
    have hq2 : q.2 ∈ Icc a b := ⟨hq.1.trans hq.2.2.1,hq.2.2.2⟩
    exact ⟨(hG.mapsTo hq1).1,hG.strictMonoOn.monotoneOn hq1 he hq.2.1,
      hG.strictMonoOn.monotoneOn hq1 hq2 hq.2.2.1,(hG.mapsTo hq2).2⟩
  · intro hp
    have hp1 : p.1 ∈ Icc c d := ⟨hp.1,hp.2.1.trans (hG.mapsTo he).2⟩
    have hp2 : p.2 ∈ Icc c d := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
    have hGi : Gi p.1 ≤ e := by
      have hh := hG.symm.strictMonoOn.monotoneOn hp1 (hG.mapsTo he) hp.2.1
      rwa [hG.leftInvOn he] at hh
    refine ⟨(Gi p.1,Gi p.2),⟨(hG.mapsTo_inv hp1).1,hGi,
      hG.symm.strictMonoOn.monotoneOn hp1 hp2 hp.2.2.1,(hG.mapsTo_inv hp2).2⟩,?_⟩
    exact Prod.ext (hG.rightInvOn hp1) (hG.rightInvOn hp2)

/-- Graph node BN-11(ii), restricting the initial-cone gauge to the
shared outgoing cone. The inverse and
its C4 regularity are inherited; no new gauge is postulated. -/
theorem bn11_restrict_gauge {a b c d e : ℝ} {G Gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d))
    (he : e ∈ Ico a b) :
    IsIncrDiffeoOn 4 G Gi (Icc e b) (Icc (G e) d) := by
  have he' : e ∈ Icc a b := ⟨he.1,he.2.le⟩
  have hsub : Icc e b ⊆ Icc a b := Icc_subset_Icc he.1 le_rfl
  have hsub' : Icc (G e) d ⊆ Icc c d := Icc_subset_Icc (hG.mapsTo he').1 le_rfl
  refine ⟨ordConnected_Icc,ordConnected_Icc,
    ⟨e,⟨le_rfl,he.2.le⟩,b,⟨he.2.le,le_rfl⟩,he.2.ne⟩,
    ?_,?_,fun x hx => hG.leftInvOn (hsub hx),fun x hx => hG.rightInvOn (hsub' hx),
    hG.contDiffOn.mono hsub,hG.contDiffOn_inv.mono hsub',hG.strictMonoOn.mono hsub⟩
  · intro x hx
    exact ⟨hG.strictMonoOn.monotoneOn he' (hsub hx) hx.1,(hG.mapsTo (hsub hx)).2⟩
  · intro y hy
    refine ⟨?_,(hG.mapsTo_inv (hsub' hy)).2⟩
    have hh := hG.symm.strictMonoOn.monotoneOn (hG.mapsTo he') (hsub' hy) hy.1
    rwa [hG.leftInvOn he'] at hh

/-- Graph node BN-11(iii), solution transport on the exact occupied
polygon. All three transformed fields
are explicit pullbacks of the same solution; the lapse includes both
Jacobian factors. GT-32 supplies all five equations and the full C3/C4
regularity. -/
theorem bn11_polygon_solution {Λ a b c d e : ℝ} {G Gi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d)) (he : e ∈ Icc a b)
    (hsol : IsDoubleNullSolution 3 Λ (kM a e b) Ω r φ) :
    IsDoubleNullSolution 3 Λ (kM c (G e) d)
      (fun p => Ω (Gi p.1,Gi p.2)/
        (derivWithin G (Icc a b) (Gi p.1)*derivWithin G (Icc a b) (Gi p.2)))
      (fun p => r (Gi p.1,Gi p.2)) (fun p => φ (Gi p.1,Gi p.2)) := by
  have hsub : kM a e b ⊆ Icc a b ×ˢ Icc a b := by
    intro p hp
    exact ⟨⟨hp.1,hp.2.1.trans he.2⟩,⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩⟩
  have hids (p : ℝ × ℝ) (hp : p ∈ kM a e b) :
      Gi (G p.1) = p.1 ∧ Gi (G p.2) = p.2 :=
    ⟨hG.leftInvOn (hsub hp).1,hG.leftInvOn (hsub hp).2⟩
  apply (isDoubleNullSolution_reparam_iff
    (show IsNullReparam 4 G Gi G Gi (Icc a b) (Icc c d) (Icc a b) (Icc c d)
      (kM a e b) (kM c (G e) d) from
      ⟨hG,hG,hsub,(bn11_polygon_image hG he).symm⟩) ?_ ?_ ?_).mpr hsol
  · intro p hp
    simp only [(hids p hp).1,(hids p hp).2]
  · intro p hp
    simp only [(hids p hp).1,(hids p hp).2]
  · intro p hp
    simp only [(hids p hp).1,(hids p hp).2]

/-- Graph node BN-11(ii), endpoint labels. Increasing surjectivity fixes both endpoint images, so
the final forward polygon has exactly the source top boundary. -/
theorem bn11_gauge_endpoints {a b c d : ℝ} {G Gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc c d)) (hab : a ≤ b) :
    G a = c ∧ G b = d := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hcd : c ≤ d := (hG.mapsTo ha).1.trans (hG.mapsTo ha).2
  have hc : c ∈ Icc c d := ⟨le_rfl,hcd⟩
  have hd : d ∈ Icc c d := ⟨hcd,le_rfl⟩
  constructor
  · apply le_antisymm _ (hG.mapsTo ha).1
    have hh := hG.strictMonoOn.monotoneOn ha (hG.mapsTo_inv hc) (hG.mapsTo_inv hc).1
    rwa [hG.rightInvOn hc] at hh
  · apply le_antisymm (hG.mapsTo hb).2
    have hh := hG.strictMonoOn.monotoneOn (hG.mapsTo_inv hd) hb (hG.mapsTo_inv hd).2
    rwa [hG.rightInvOn hd] at hh

/-- Graph node BN-11(ii)-(iii), the forward triangle in the common
gauge. The source gauges are composed
on their actual common cone interval. The occupied forward polygon
and the shared-cone identity are both conclusions. -/
theorem bn11_forward_polygon {Λ a b e L D : ℝ} {G Gi g gi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc 0 D))
    (hg : IsIncrDiffeoOn 4 g gi (Icc e b) (Icc 0 L))
    (he : e ∈ Ico a b)
    (hsol : IsDoubleNullSolution 3 Λ (kM 0 L L) Ω r φ) :
    let H := G ∘ gi
    let Hi := g ∘ Gi
    IsIncrDiffeoOn 4 H Hi (Icc 0 L) (Icc (G e) D) ∧
    (∀ ξ ∈ Icc e b, H (g ξ) = G ξ) ∧
    H 0 = G e ∧ H L = D ∧
    (fun p : ℝ × ℝ => (H p.1,H p.2)) '' kM 0 L L = kM (G e) D D ∧
    IsDoubleNullSolution 3 Λ (kM (G e) D D)
      (fun p => Ω (Hi p.1,Hi p.2)/
        (derivWithin H (Icc 0 L) (Hi p.1)*derivWithin H (Icc 0 L) (Hi p.2)))
      (fun p => r (Hi p.1,Hi p.2)) (fun p => φ (Hi p.1,Hi p.2)) := by
  intro H Hi
  obtain ⟨hH,hcone⟩ := bn11_composed_gauge (bn11_restrict_gauge hG he) hg
  have hL : L ∈ Icc 0 L := by
    have hb := hg.mapsTo (show b ∈ Icc e b from ⟨he.2.le,le_rfl⟩)
    exact ⟨hb.1.trans hb.2,le_rfl⟩
  have hend := bn11_gauge_endpoints hH hL.1
  refine ⟨hH,hcone,hend.1,hend.2,?_,?_⟩
  · simpa only [hend.2] using bn11_polygon_image hH hL
  · simpa only [hend.2] using bn11_polygon_solution hH hL hsol

end CriticalCollapse.BnChainB
