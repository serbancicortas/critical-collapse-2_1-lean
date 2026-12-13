module

public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer
public import CriticalCollapse.Proofs.RrChainD.BootstrapReferenceContinuation

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set DoubleNull Geom LocRi191 Gcc258 Rrx294

/-- STRIP2-G/J source construction (GT-CONT §2.9, STRIP2-CLOSE §2.10).
Continuation from a closed positive reference can be applied with that
reference in the physical V chart. The radius and scalar traces use the
literal chart map and the corner lapse uses its forward Jacobian. Both
radius-derivative signs are transported by GT-32. -/
theorem strip2GJ_physicalCoverage_fromReference {Λ uIn t X eta VC : ℝ}
    {ξ ξi : ℝ → ℝ} {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    {Ωd rd φd Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hV : VC < 0) (hseam : t < ξ VC) (htop : ξ 0 ≤ X)
    (hξ : IsIncrDiffeoOn 4 ξ ξi (Icc VC 0) (Icc (ξ VC) (ξ 0)))
    (hdata : MixedData 3 Λ uIn t X eta a XL Ωd rd φd)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d)
    (hKnown : kM uIn t X ∩ {p : ℝ × ℝ | p.2 ≤ ξ VC} ⊆ d.domain)
    (hRef : IsDoubleNullSolution 3 Λ (strip2 uIn t VC) Ω r φ)
    (hrPos : ∀ p ∈ strip2 uIn t VC, 0 < r p)
    (hOut : ∀ V ∈ Icc VC 0, r (t,V) = (XL (ξ V)).1 ∧ φ (t,V) = (XL (ξ V)).2.2)
    (hIn : ∀ u ∈ Icc uIn t, r (u,VC) = d.radius (u,ξ VC) ∧
      φ (u,VC) = d.scalar (u,ξ VC))
    (hrV : ∀ V ∈ Icc VC 0, 0 < partialV (strip2 uIn t VC) r (t,V))
    (hrU : ∀ u ∈ Icc uIn t, partialU (strip2 uIn t VC) r (u,VC) < 0)
    (hΩ : Ω (t,VC)/derivWithin ξ (Icc VC 0) VC = Real.exp (XL (ξ VC)).2.1) :
    (Icc uIn t ×ˢ Icc (ξ VC) (ξ 0)) ⊆ d.domain ∧
      ∀ p ∈ strip2 uIn t VC,
        d.lapse (p.1,ξ p.2)*derivWithin ξ (Icc VC 0) p.2 = Ω p ∧
          d.radius (p.1,ξ p.2) = r p ∧ d.scalar (p.1,ξ p.2) = φ p := by
  let R := Icc uIn t ×ˢ Icc VC 0
  let R' := Icc uIn t ×ˢ Icc (ξ VC) (ξ 0)
  let O := fun p : ℝ × ℝ => Ω (p.1,ξi p.2)/derivWithin ξ (Icc VC 0) (ξi p.2)
  let r' := fun p : ℝ × ℝ => r (p.1,ξi p.2)
  let φ' := fun p : ℝ × ℝ => φ (p.1,ξi p.2)
  have hR : R = strip2 uIn t VC := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩, fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩
  have hRefR : IsDoubleNullSolution 3 Λ R Ω r φ := hR ▸ hRef
  have hwidth := hξ.strictMonoOn ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV
  have hrep := strip2G_mixedRectangleReparam hdata.u_lt hξ
  have hRad (p : ℝ × ℝ) (hp : p ∈ R) : r' (id p.1,ξ p.2) = r p := by
    dsimp [r']
    rw [hξ.leftInvOn hp.2]
  have hPhi (p : ℝ × ℝ) (hp : p ∈ R) : φ' (id p.1,ξ p.2) = φ p := by
    dsimp [φ']
    rw [hξ.leftInvOn hp.2]
  have hLapse (p : ℝ × ℝ) (hp : p ∈ R) :
      O (id p.1,ξ p.2) = Ω p/(derivWithin id (Icc uIn t) p.1*derivWithin ξ (Icc VC 0) p.2) := by
    have hId : derivWithin id (Icc uIn t) p.1 = 1 :=
      (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc hdata.u_lt _ hp.1)
    dsimp [O]
    rw [hξ.leftInvOn hp.2,hId,one_mul]
  have hSol' : IsDoubleNullSolution 3 Λ R' O r' φ' :=
    (isDoubleNullSolution_reparam_iff hrep hRad hPhi hLapse).mpr hRefR
  have hJets (p : ℝ × ℝ) (hp : p ∈ R) :=
    partials_r_of_reparam hrep (by norm_num : 1 ≤ 3) hRefR.2.1
      (hRefR.2.2.2.1.of_le (by norm_num)) hRad hp
  have hLeft : ξi (ξ VC) = VC := hξ.leftInvOn ⟨le_rfl,hV.le⟩
  obtain ⟨hCov,_,hEq⟩ := strip2GJ_mixedCoverage_fromReference hΛ hseam hwidth htop
    hdata d hmax hKnown hSol'
    (fun p hp => hrPos _ (hR ▸ (hrep.mem hp).1))
    (fun x hx => by
      have heq := hξ.rightInvOn hx
      simpa only [r',φ',heq] using hOut (ξi x) (hξ.mapsTo_inv hx))
    (fun u hu => by simpa only [r',φ',hLeft] using hIn u hu)
    (fun x hx => by
      have hv := hξ.mapsTo_inv hx
      have hj := (hJets (t, ξi x) ⟨⟨hdata.u_lt.le,le_rfl⟩,hv⟩).2
      simp only [id_eq, hξ.rightInvOn hx] at hj
      rw [hj]
      exact mul_pos (hξ.symm.derivWithin_pos (by norm_num) hx)
        (by simpa only [← hR] using hrV _ hv))
    (fun u hu => by
      have hj := (hJets (u,VC) ⟨hu,⟨le_rfl,hV.le⟩⟩).1
      rw [show id u = u from rfl] at hj
      rw [hj]
      exact mul_neg_of_pos_of_neg (hrep.hf.symm.derivWithin_pos (by norm_num) hu)
        (by simpa only [← hR] using hrU _ hu))
    (by simpa only [O,hLeft] using hΩ)
  refine ⟨hCov, ?_⟩
  intro p hp
  have hpR : p ∈ R := hR.symm ▸ hp
  obtain ⟨hO,hr,hφ⟩ := hEq (p.1,ξ p.2) (hrep.mem_image hpR).1
  change d.lapse (p.1,ξ p.2) = O (p.1,ξ p.2) at hO
  change d.radius (p.1,ξ p.2) = r' (p.1,ξ p.2) at hr
  change d.scalar (p.1,ξ p.2) = φ' (p.1,ξ p.2) at hφ
  rw [hO, show O (p.1,ξ p.2) = Ω p/derivWithin ξ (Icc VC 0) p.2 by
    dsimp [O]; rw [hξ.leftInvOn hpR.2], div_mul_cancel₀ _ (hξ.derivWithin_pos (by norm_num) hpR.2).ne']
  exact ⟨rfl, hr.trans (hRad p hpR), hφ.trans (hPhi p hpR)⟩

end CriticalCollapse.RrChainD
