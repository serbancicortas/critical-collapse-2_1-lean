module

public import CriticalCollapse.Proofs.NonColl.WholeConeRay
public import CriticalCollapse.Proofs.EpsChainA.CanonicalCone

set_option autoImplicit false

@[expose] public section

namespace CriticalCollapse.NonColl
open Set B0 Eps290
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(L.2303–2328): on the full old-V interval the two prescribed lapse
traces satisfy a single Ray equation. The negative part is transported
with the paper Jacobian, and the exterior equation supplies the trace
at V=0 and beyond. All derivatives are within their cone intervals. -/
theorem nonCollapsingDataDefinition_wholeConeSourceRay
    {n : ℕ} (hn : 1 ≤ n) {t VC V₀ ε : ℝ} (ht : t < 0)
    (hLC : b0VGamma n t < VC) (hC : VC < 0) (hV₀ : 0 < V₀)
    {r φ : ℝ × ℝ → ℝ} {O OB G : ℝ → ℝ}
    (cr : ContDiffOn ℝ 2 (fun V => r (t,V)) (Icc (b0VGamma n t) V₀))
    (cφ : ContDiffOn ℝ 1 (fun V => φ (t,V)) (Icc (b0VGamma n t) V₀))
    (crI : ContDiffOn ℝ 2 (fun v => r (t,b0Vchart n v)) (Ico t 0))
    (cφI : ContDiffOn ℝ 1 (fun v => φ (t,b0Vchart n v)) (Ico t 0))
    (drI : ∀ v ∈ Ico t 0, 0 < derivWithin (fun s => r (t,b0Vchart n s)) (Ico t 0) v)
    (drE : ∀ V ∈ Icc VC V₀, 0 < derivWithin (fun s => r (t,s)) (Icc VC V₀) V)
    (cG : ContDiffOn ℝ 1 G (Icc (b0VGamma n t) V₀))
    (pG : ∀ V ∈ Icc (b0VGamma n t) V₀, 0 < G V)
    (pO : ∀ v ∈ Ico t 0, 0 < O v)
    (dO : ∀ v ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t ε (fun s => r (t,b0Vchart n s))
        (fun s => φ (t,b0Vchart n s)) v) (Ico t 0) v)
    (dOB : ∀ V ∈ Icc VC V₀, HasDerivWithinAt (fun s => Real.log (OB s))
      (exteriorLapseCoefficient VC V₀ ε (fun s => r (t,s)) (fun s => φ (t,s)) V) (Icc VC V₀) V)
    (gI : ∀ V ∈ Ico (b0VGamma n t) 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (gE : EqOn G OB (Icc VC V₀)) :
    (∀ V ∈ Icc (b0VGamma n t) V₀, 0 < derivWithin (fun s => r (t,s))
      (Icc (b0VGamma n t) V₀) V) ∧
    ∀ V ∈ Icc (b0VGamma n t) V₀, HasDerivWithinAt (fun s => Real.log (G s))
      (raychaudhuriCoefficient (Icc (b0VGamma n t) V₀) ε
        (fun s => r (t,s)) (fun s => φ (t,s)) V) (Icc (b0VGamma n t) V₀) V := by
  let L := b0VGamma n t
  let I := Icc L V₀
  let S := Ico L 0
  let T := Ico t 0
  let E := Icc VC V₀
  let k := GammaCe.inverseOutgoingChart n
  let rV := fun V => r (t,V)
  let φV := fun V => φ (t,V)
  let rv := fun v => r (t,b0Vchart n v)
  let φv := fun v => φ (t,b0Vchart n v)
  have hL : L < 0 := hLC.trans hC
  have hbase : k L = t := by
    rw [show k = GammaCe.inverseOutgoingChart n from rfl,
      GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have h := b0Vchart_b0vOfV hn hL
    exact le_antisymm
      ((b0Vchart_le_iff hn (b0vOfV_neg hL) ht).mp h.le)
      ((b0Vchart_le_iff hn ht (b0vOfV_neg hL)).mp h.symm.le)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hL.trans hV₀)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Ico L 0
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Ico t 0
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_Icc (hC.trans hV₀)
  have subS : S ⊆ I := fun _ h => ⟨h.1,h.2.le.trans hV₀.le⟩
  have subE : E ⊆ I := Icc_subset_Icc hLC.le le_rfl
  obtain ⟨ck,hmap,hJ⟩ := inverseOutgoingChart_on_overlap hn hL hbase.ge
  have hcoord (V : ℝ) (hV : V ∈ S) : b0Vchart n (k V) = V := by
    rw [show k = GammaCe.inverseOutgoingChart n from rfl,
      GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hV.2]
  have eR : EqOn (rv ∘ k) rV S := fun V hV => by simp [rv,rV,hcoord V hV]
  have eφ : EqOn (φv ∘ k) φV S := fun V hV => by simp [φv,φV,hcoord V hV]
  have dR : ∀ V ∈ I, 0 < derivWithin rV I V := by
    intro V hV
    by_cases hnV : V < 0
    · have hVS : V ∈ S := ⟨hV.1,hnV⟩
      rw [← derivWithin_subset subS (hS V hVS) (cr.differentiableOn (by norm_num) V hV),
        ← derivWithin_congr eR (eR hVS)]
      rw [((crI.differentiableOn (by norm_num) _ (hmap hVS)).hasDerivWithinAt.comp V
        (ck.differentiableOn (by norm_num) V hVS).hasDerivWithinAt hmap).derivWithin (hS V hVS)]
      exact mul_pos (drI _ (hmap hVS)) (hJ V hVS).2
    · have hVE : V ∈ E := ⟨hC.le.trans (le_of_not_gt hnV),hV.2⟩
      rw [← derivWithin_subset subE (hE V hVE) (cr.differentiableOn (by norm_num) V hV)]
      exact drE V hVE
  have eG : EqOn (fun V => Real.log (G V))
      (fun V => Real.log (derivWithin k S V * O (k V))) S := fun V hV => by
    change Real.log (G V) = Real.log (derivWithin (GammaCe.inverseOutgoingChart n) S V *
      O (GammaCe.inverseOutgoingChart n V))
    rw [gI V hV,(hJ V hV).1,GammaCe.outgoingJacobian_sourceFormula n hV.2]
  have dS := nonCollapsingDataDefinition_pullbackConeRay hS hT crI cφI ck hmap
    drI (fun V hV => (hJ V hV).2) pO dO
  have cLog : ContDiffOn ℝ 1 (fun V => Real.log (G V)) I :=
    cG.log (fun V hV => (pG V hV).ne')
  have resS := raychaudhuriCoefficient_restrict subS hS hI ε cr cφ
  have resE := raychaudhuriCoefficient_restrict subE hE hI ε cr cφ
  refine ⟨dR,?_⟩
  intro V hV
  have dFull := (cLog.differentiableOn (by norm_num) V hV).hasDerivWithinAt
  apply dFull.congr_deriv
  by_cases hnV : V < 0
  · have hVS : V ∈ S := ⟨hV.1,hnV⟩
    have hd := (dS V hVS).congr_of_mem eG hVS
    have hd := (hS V hVS).eq_deriv _ (dFull.mono subS) hd
    exact hd.trans ((raychaudhuriCoefficient_congr ε eR eφ hVS).trans (resS hVS))
  · have hVE : V ∈ E := ⟨hC.le.trans (le_of_not_gt hnV),hV.2⟩
    have hd := (dOB V hVE).congr_of_mem (fun _ h => congrArg Real.log (gE h)) hVE
    exact ((hE V hVE).eq_deriv _ (dFull.mono subE) hd).trans (resE hVE)

end CriticalCollapse.NonColl
