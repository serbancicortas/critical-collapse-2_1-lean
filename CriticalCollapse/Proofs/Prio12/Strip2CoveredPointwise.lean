module

public import CriticalCollapse.Proofs.RrChainD.ActualBulkTransfer
public import CriticalCollapse.Proofs.RrChainD.ActualStripEdgeBounds
public import CriticalCollapse.Proofs.RrChainD.GUniformDerivation

@[expose] public section

namespace CriticalCollapse.Prio12
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC RrChainD DoubleNull

/-- STRIP2-CLOSE §§3–4. On a covered prescribed strip, obtain the
complete pointwise and regularity package from the physical zeroth-order
comparisons and the permitted tangential scalar estimate on the seam.
The outgoing jets are derived from the prescribed data. The quantitative
inputs are local analytic rows on the same development. -/
theorem strip2G_coveredPointwise {n : ℕ} {c Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (CZ : ℝ) (hCZ : 1 ≤ CZ) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ eps
      let t := uEps eps
      let G := strip2 uIn t vE
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.phi (t,V) = D.phi (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc vE 0, V < 0 →
        E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t, |partialU E.domainEps E.phiEps (u,vE)| ≤ CZ*|u|^(-1:ℝ)) →
      (∀ p ∈ G,
        CZ⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) ≤ partialV E.domainEps E.radiusEps p ∧
        partialV E.domainEps E.radiusEps p ≤ CZ*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        CZ⁻¹*|p.1|^(c^2) ≤ E.OmegaEpsSq p ∧ E.OmegaEpsSq p ≤ CZ*|p.1|^(c^2) ∧
        |E.radiusEps p-|p.1|/2| ≤ CZ*|p.1|^(c^2+2) ∧
        |partialU E.domainEps E.radiusEps p+1/2| ≤ CZ*|p.1|^(c^2+1)) →
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
    (ContDiffOn ℝ 3 φw (Dw) ∧
      ContDiffOn ℝ 3 Lw (Dw) ∧
      ContDiffOn ℝ 4 rw (Dw) ∧
      ∀ p ∈ Dw,
        CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
        partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
        (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
        |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
        |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(2*m-3)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) ∧
        |partialU Dw φw p| ≤ CG*|p.1|^(-1:ℝ)) := by
  obtain ⟨UW,hUW,B,hB,wRows⟩ := strip2G_actualJacobianComparisons n hn Λ hΛ
  obtain ⟨UE,hUE,hUE1,eE,heE,heE1,K,hK,CE,hCE,eRows⟩ :=
    strip2GJ_actualStripEdgeBounds n hn Λ hΛ A hA
  let m : ℝ := n
  let L := 4*(B*CZ*B^(2*m-1))
  let C := max CE L
  have hC : 1 ≤ C := hCE.trans (le_max_left _ _)
  have hCZ0 := one_pos.trans_le hCZ
  have hm : 4 ≤ m := by
    change (4 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hm1 : 0 ≤ 2*m-1 := by linarith
  have hc0 := (rrP_sourceParameterBounds hn hc).1
  have ha : (3 : ℝ)/4 ≤ c^2 := by linarith only [hc0]
  have hZL : CZ ≤ L := by
    calc
      CZ ≤ B*CZ := le_mul_of_one_le_left hCZ0.le hB
      _ ≤ B*CZ*B^(2*m-1) := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB hm1)
      _ ≤ L := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hZC : CZ ≤ C := hZL.trans (le_max_right _ _)
  obtain ⟨UG,hUG,_,CG,hCG,gRows⟩ :=
    strip2G_uniformAnalyticClosure (Λ := Λ) ha hm hK hC
  let U := min (1/2) (min UW (min UE (min UG (4*CZ)⁻¹)))
  have hU0 : 0 < U := lt_min (by norm_num) (lt_min hUW
    (lt_min hUE (lt_min hUG (by positivity))))
  have hU1 : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,hU0,hU1.trans (by norm_num),eE,heE,heE1,CG,hCG,?_⟩
  intro uIn huIn eps he heB he1 V0 hV0 D E S vE t G
    hD hCenter hR hCurve hF hO hcover hIncoming hBulk a0 m' T γ w wE fi Dw Ωw rw φw Lw
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hu1 : -1 < uIn := by linarith only [huIn.1,hU1]
  have hu : uIn < t := ((bn01_between_iff huIn.2 hu1 he).mpr he1).1
  have hVC := (rrP_actualVSeamUnit D E he).1
  have hAll := huAbs
  simp only [U,le_min_iff] at hAll
  obtain ⟨_,hUW',hUE',hUG',hSmall⟩ := hAll
  have admissible {V : ℝ} (hV : |uIn| ≤ V) : uIn ∈ Ico (-V) 0 := by
    refine ⟨?_,huIn.2⟩
    rw [abs_of_neg huIn.2] at hV
    linarith only [hV]
  have he1' : eps < 1 := heB.trans_lt (heE1.trans_lt (by norm_num))
  have hCompare := wRows c eps uIn V0 hc he he1' (admissible hUW') hu.le hV0 D E hD hCenter hR hO
  obtain ⟨hw,hW1,hWidth,hWidthPow,hSol,hEdges⟩ :=
    eRows c hc uIn (admissible hUE') eps ⟨he,heB⟩ hu V0 hV0 D E
      hD hCenter hCurve hR hF hO hcover
  obtain ⟨hL,hChartBulk⟩ := strip2G_actualBulkRows E hu hVC hV0 hcover
    (show 0 ≤ c^2 by positivity) hm1 hB hCZ hSmall hCompare hBulk
  have hInv := inv_anti₀ (one_pos.trans_le hL) (le_max_right CE L)
  have up {b x y : ℝ} (hb : b ≤ C) (hy : 0 ≤ y) (hx : x ≤ b*y) : x ≤ C*y :=
    hx.trans (mul_le_mul_of_nonneg_right hb hy)
  have hRad (p : ℝ × ℝ) (hp : p ∈ Dw) : |p.1| ≤ C*rw p := by
    have hPos := lt_of_lt_of_le (abs_pos.mpr (hp.2.1.trans_lt (uEps_neg he)).ne)
      (hChartBulk p hp).1
    have hr0 : 0 ≤ rw p :=
      ((mul_pos_iff.mp hPos).resolve_right (fun h => (one_pos.trans_le hL).not_gt h.1)).2.le
    exact up (le_max_right _ _) hr0 (hChartBulk p hp).1
  have hTangential (u : ℝ) (hu' : u ∈ Icc uIn t) :
      |partialU Dw φw (u,wE)| ≤ C*|u|^(-1 : ℝ) := by
    have hEq : partialU Dw φw (u,wE) = partialU E.domainEps E.phiEps (u,vE) :=
      (strip2G_actualChartTangential (a := c^2) E hu hVC hV0 hcover).2 u hu'
    rw [hEq]
    exact up hZC (by positivity) (hIncoming u hu')
  have hEdge1 (y : ℝ) (hy : y ∈ Icc wE 0) := up (le_max_left CE L)
    (by positivity) (hEdges y hy).2.2.2.1
  have hEdge2 (y : ℝ) (hy : y ∈ Icc wE 0) := up (le_max_left CE L)
    (by positivity) (hEdges y hy).2.2.2.2.1
  have hEdge3 (y : ℝ) (hy : y ∈ Icc wE 0) := up (le_max_left CE L)
    (by positivity) (hEdges y hy).2.2.2.2.2.1
  have hLapse1 (y : ℝ) (hy : y ∈ Icc wE 0) := up (le_max_left CE L)
    (by positivity) (hEdges y hy).2.2.2.2.2.2.1
  have hLapse2 (y : ℝ) (hy : y ∈ Icc wE 0) := up (le_max_left CE L)
    (by positivity) (hEdges y hy).2.2.2.2.2.2.2.1
  have hSize (p : ℝ × ℝ) (hp : p ∈ Dw) := up (le_max_right CE L) (abs_nonneg _)
    (hChartBulk p hp).2.1
  have hRu (p : ℝ × ℝ) (hp : p ∈ Dw) := (hChartBulk p hp).2.2.1.trans (le_max_right CE L)
  have hRvLo (p : ℝ × ℝ) (hp : p ∈ Dw) :=
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hChartBulk p hp).2.2.2.1
  have hRvHi (p : ℝ × ℝ) (hp : p ∈ Dw) := up (le_max_right CE L) (by positivity)
    (hChartBulk p hp).2.2.2.2.1
  have hΩLo (p : ℝ × ℝ) (hp : p ∈ Dw) :=
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hChartBulk p hp).2.2.2.2.2.1
  have hΩHi (p : ℝ × ℝ) (hp : p ∈ Dw) := up (le_max_right CE L) (by positivity)
    (hChartBulk p hp).2.2.2.2.2.2
  exact gRows hu (uEps_neg he) hw hUG' hW1 hSol hWidth hWidthPow
    hRad hSize hRu hRvLo hRvHi hΩLo hΩHi hEdge1 hEdge2 hEdge3 hLapse1 hLapse2 hTangential

end CriticalCollapse.Prio12
