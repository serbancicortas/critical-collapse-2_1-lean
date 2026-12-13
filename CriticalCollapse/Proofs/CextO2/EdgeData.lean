module

public import CriticalCollapse.Proofs.CextO2.OldSup
public import CriticalCollapse.Proofs.CextO2.ConeHolder
public import CriticalCollapse.Proofs.CextO2.FarTop
public import CriticalCollapse.Proofs.CextO2.Persistence

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi CextO CtxHol ZClass
open scoped ENNReal

/-- Explicit initial-edge Holder coefficient from the constraint,
. This intermediate coefficient permits quadratic
M dependence; the sharp linear-in-M CTX-STRIP contract is not asserted. -/
noncomputable def coneHolderCoefficient (K M a α β δ : ℝ) : ℝ :=
  let P := M/4
  let H := ((((δ/2)^(-(1/2:ℝ))+4*(δ/2)^(-α))*M)/4*(1/2:ℝ)^α)*a^(α-β)
  let E := a^(1-β)
  K*(P*E)+(P*E)*K+2*((a*K)*H+(a*(P*E)+E*K)*P)

/-- Graph node CTX-STRIP, all actual far-edge inputs
: the six tangential suprema and six Holder
seminorms are controlled by the actual previous-triangle T2 and explicit
initial-data coefficients. No edge input remains assumed. -/
theorem ctxStrip_farEdgeBounds {Λ R a α K M ε τ C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα0 : 1/2 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hε : 0 < ε) (hτε : 3*ε < τ) (hτa : τ < a) (haR : a ≤ 2*R)
    (hTop : truncatedTopTwo α (τ-ε) Ω r φ ≤ ENNReal.ofReal C) :
    let F := (ε/2)^(-(1/2:ℝ))+4*(ε/2)^(-α)
    edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤
      ENNReal.ofReal (3*C+M/4+(K^2+a*K*M/2)) ∧
    edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤
      ENNReal.ofReal ((F+2)*C+F*M/4*(1/2:ℝ)^α+
        coneHolderCoefficient K M a α (α-1/2) ε) := by
  let Iu := Icc (0:ℝ) (τ-3*ε)
  let Iv := Icc (τ-2*ε) τ
  let F := (ε/2)^(-(1/2:ℝ))+4*(ε/2)^(-α)
  let H₀ := F*M/4*(1/2:ℝ)^α
  let W := coneHolderCoefficient K M a α (α-1/2) ε
  have ha : 0 < a := by linarith
  have hK := ctxPersStep0_one_le_K hdev ha.le hb
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hW : 0 ≤ W := by dsimp [W,coneHolderCoefficient]; positivity
  have hprev : τ-ε ∈ Ioo 0 a := ⟨by linarith,by linarith⟩
  have hTop' : topTwo α (rhoTDomain (centreTriangle 0 (τ-ε)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C := hTop
  have hOld := ctxStrip_oldEdgeSup hdev hfill hprev hC le_rfl
    (by linarith : (0:ℝ) < τ-3*ε) (by linarith : τ-3*ε ≤ τ-2*ε)
    (by linarith : τ-2*ε ≤ τ-ε) hTop'
  have hOldφ := ctxStrip_oldScalarEdge hdev hfill hprev (by linarith) hα1.le hε hC le_rfl
    (by linarith : (0:ℝ) < τ-3*ε) (by linarith : τ-3*ε+ε ≤ τ-2*ε)
    (by linarith : τ-2*ε ≤ τ-ε) hTop'
  have hOldω := ctxStrip_oldLogLapseEdge hdev hfill hprev hα0.le hC le_rfl
    (by linarith : (0:ℝ) < τ-3*ε) (by linarith : τ-3*ε ≤ τ-2*ε)
    (by linarith : τ-2*ε ≤ τ-ε) hTop'
  have hOldr := ctxStrip_oldRadiusEdge hdev hfill hprev hα0.le hC le_rfl
    (by linarith : (0:ℝ) < τ-3*ε) (by linarith : τ-3*ε ≤ τ-2*ε)
    (by linarith : τ-2*ε ≤ τ-ε) hTop'
  obtain ⟨hConeφSup,hConeφHolder⟩ := ctxStrip_coneScalarEdge hdev hd hNorm (by linarith) hα1.le hM hε
    (by linarith : ε ≤ τ-2*ε) (by linarith : τ-2*ε < τ) (hτa.le.trans haR)
  have hConeωSup := ctxStrip_coneLogLapseSup hdev hb hd hNorm (by linarith) hα1.le hM
    (by linarith : 0 < τ-2*ε) (by linarith : τ-2*ε < τ) (hτa.le.trans haR) hτa.le
  have hConeωHolder := ctxStrip_coneLogLapseHolder (β := α-1/2) hdev hb hd hNorm (by linarith)
    hα1.le (by linarith) hM hε (by linarith : ε ≤ τ-2*ε)
    (by linarith : τ-2*ε < τ) (hτa.le.trans haR) hτa.le
  change holderSemi1 (α-1/2) Iv (iteratedDerivWithin 2 (fun v => Real.log (Ω (0,v))) Iv) ≤
    ENNReal.ofReal W at hConeωHolder
  obtain ⟨_,hConerSup,hConerHolder⟩ := ctxStrip_coneRadiusEdge hdev
    (by linarith : 0 ≤ τ-2*ε) (by linarith : τ-2*ε < τ) (hτa.le.trans haR) (α-1/2)
  constructor
  · calc edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ =
        (supNorm1 Iu (iteratedDerivWithin 2 (fun u => φ (u,τ-2*ε)) Iu)+
          supNorm1 Iu (iteratedDerivWithin 2 (fun u => Real.log (Ω (u,τ-2*ε))) Iu)+
          supNorm1 Iu (iteratedDerivWithin 3 (fun u => r (u,τ-2*ε)) Iu))+
        (supNorm1 Iv (iteratedDerivWithin 2 (fun v => φ (0,v)) Iv)+
          supNorm1 Iv (iteratedDerivWithin 2 (fun v => Real.log (Ω (0,v))) Iv)+
          supNorm1 Iv (iteratedDerivWithin 3 (fun v => r (0,v)) Iv)) := by
            dsimp only [edgeTwoSup,Iu,Iv]; ac_rfl
      _ ≤ ENNReal.ofReal (3*C)+(ENNReal.ofReal (M/4)+ENNReal.ofReal (K^2+a*K*M/2)+0) := by
        exact add_le_add hOld (add_le_add (add_le_add hConeφSup hConeωSup) (le_of_eq hConerSup))
      _ = _ := by
        simp only [add_zero]
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  · calc edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤
        ENNReal.ofReal (F*C)+ENNReal.ofReal H₀+ENNReal.ofReal C+ENNReal.ofReal W+ENNReal.ofReal C+0 := by
          dsimp only [edgeTwo]
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hOldφ hConeφHolder) hOldω)
            hConeωHolder) hOldr) (le_of_eq hConerHolder)
      _ = _ := by
        simp only [add_zero]
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp only [H₀,F,W]
        ring

end CriticalCollapse.CextO2
