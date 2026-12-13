module

public import CriticalCollapse.Proofs.CextO2.EdgeData
public import CriticalCollapse.Proofs.CextO3.C3Cover

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt CextO2 CextO3 BdBondi CtxHol ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual low-order far edge cap
(619–622): the old T2 cap and the original Y cap
control every low tangential edge supremum on the scheduled rectangle.
This supplies the low coefficients of the top-order affine estimate. -/
theorem c3Upg_far_low_edges_le {Λ R a α K M eta τ l0 C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hD : centreTriangle 0 a ⊆ D) (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a)
    (hstep : eta=l0/4) (haR : a ≤ 2*R)
    (hTop : truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) :
    edgeTwoSup 0 (τ-eta+eta/4) (τ-eta/2) (min a (τ-eta+2*l0)) Ω r φ ≤
      ENNReal.ofReal (3*C+M/4+(K^2+a*K*M/2)) := by
  let uB := τ-eta+eta/4
  let vB := τ-eta/2
  let vT := min a (τ-eta+2*l0)
  let Iu := Icc (0:ℝ) uB
  let Iv := Icc vB vT
  have hu : 0 < uB := by dsimp [uB]; linarith
  have hv0 : 0 < vB := by dsimp [vB]; linarith
  have hv : vB < vT := by dsimp [vB,vT]; apply lt_min <;> linarith
  have hvR : vT ≤ 2*R := (min_le_left _ _).trans haR
  have hOld := ctxStrip_oldEdgeSup (u₀ := 0) (u₁ := uB) (v := vB)
    hdev (fun p hp => hD hp.1) ⟨by linarith,hτa⟩ hC le_rfl hu
    (by dsimp [uB,vB]; linarith) (by dsimp [vB]; linarith) hTop
  have hp := (ctxStrip_coneScalarEdge hdev hd hNorm (by linarith only [hα.1]) hα.2.le
    hM hv0 le_rfl hv hvR).1
  have hw := ctxStrip_coneLogLapseSup hdev hb hd hNorm (by linarith only [hα.1]) hα.2.le
    hM hv0 hv hvR (min_le_left _ _)
  have hr := (ctxStrip_coneRadiusEdge hdev hv0.le hv hvR (α-1/2)).2.1
  have hK := ctxPersStep0_one_le_K hdev (by linarith : 0 ≤ a) hb
  have ha0 : 0 ≤ a := by linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  calc edgeTwoSup 0 uB vB vT Ω r φ =
      (supNorm1 Iu (iteratedDerivWithin 2 (fun u => φ (u,vB)) Iu)+
        supNorm1 Iu (iteratedDerivWithin 2 (fun u => Real.log (Ω (u,vB))) Iu)+
        supNorm1 Iu (iteratedDerivWithin 3 (fun u => r (u,vB)) Iu))+
      (supNorm1 Iv (iteratedDerivWithin 2 (fun v => φ (0,v)) Iv)+
        supNorm1 Iv (iteratedDerivWithin 2 (fun v => Real.log (Ω (0,v))) Iv)+
        supNorm1 Iv (iteratedDerivWithin 3 (fun v => r (0,v)) Iv)) := by
          dsimp only [edgeTwoSup,Iu,Iv]; ac_rfl
    _ ≤ ENNReal.ofReal (3*C)+(ENNReal.ofReal (M/4)+ENNReal.ofReal (K^2+a*K*M/2)+0) :=
      add_le_add hOld (add_le_add (add_le_add hp hw) (le_of_eq hr))
    _ = _ := by
      simp only [add_zero]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end CriticalCollapse.Upg277
