module

public import CriticalCollapse.Proofs.FrontierSeam.SideGeometry
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section

namespace CriticalCollapse.FrontierSeam
open Set Filter Model2 NCData RrChainA Ri211
open scoped Topology

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.3, Step 0): the scalar and
log-lapse cubic traces have genuine tangential derivatives on the
positive-radius ray. The derivatives are the twice-commuted wave
sources on a contained closed rectangle. The rectangle is below the ray
and can start at the intersection with the matching curve. -/
theorem seamC3RI_cubicTrace {uIn a c Λ eps : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (ha : a < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    (hs : IsDoubleNullSolution 3 Λ (regionIEps uIn a c Λ eps) Ω r φ)
    (hData : HasCenterData (regionIEps uIn a c Λ eps) (phiCenterLog (cEps c eps)) Ω r φ) :
    let G := regionIEps uIn a c Λ eps
    let ray := {t : ℝ | (t,a) ∈ G ∧ t < a}
    ∀ u ∈ ray, ∃ dφ dL : ℝ,
      HasDerivWithinAt (fun t => ((partialV G)^[3] φ) (t,a)) dφ ray u ∧
      HasDerivWithinAt (fun t =>
        ((partialV G)^[3] (fun p => Real.log (Ω p))) (t,a)) dL ray u := by
  intro G ray u hu
  have hMono : MonotoneOn (vCurveEps c Λ eps) (Iio 0) := by
    intro x hx y hy hxy
    rw [rrP_curveFormula hc,rrP_curveFormula hc,abs_of_neg hx,abs_of_neg hy]
    have h := Real.rpow_le_rpow (show 0 ≤ -y from neg_nonneg.mpr hy.le)
      (neg_le_neg hxy) (show 0 ≤ (cEps c eps)^2+2 by positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_left h (rrP_curveCoefficient_pos hΛ).le)
  have extendRay {x y : ℝ} (hx : x ∈ ray) (hxy : x ≤ y) (hy : y < a) :
      y ∈ ray :=
    ⟨⟨hx.1.1.trans hxy,hy.le,hy.le,hx.1.2.2.2.trans
      (hMono (hx.2.trans ha) (hy.trans ha) hxy)⟩,hy⟩
  have hRay : ray.OrdConnected :=
    ⟨fun _ hx _ hy _ ht => extendRay hx ht.1 (ht.2.trans_lt hy.2)⟩
  let δ := (a-u)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hu.2]
  let I := ray ∩ Icc (u-δ) (u+δ)
  let J := Icc (a-δ) a
  let Q := I ×ˢ J
  have huI : u ∈ I := ⟨hu,by constructor <;> linarith only [hδ]⟩
  have huδ : u+δ ∈ I := by
    refine ⟨extendRay hu (by linarith only [hδ]) ?_, by constructor <;> linarith only [hδ]⟩
    dsimp [δ]
    linarith only [hu.2]
  have haJ : a ∈ J := ⟨by linarith only [hδ],le_rfl⟩
  have hI : I.OrdConnected := hRay.inter ordConnected_Icc
  have hIn : I.Nontrivial := ⟨u,huI,u+δ,huδ,by linarith only [hδ]⟩
  have hJn : J.Nontrivial :=
    ⟨a-δ,⟨le_rfl,by linarith only [hδ]⟩,a,haJ,by linarith only [hδ]⟩
  have hOff : ∀ p ∈ Q, p.1 < p.2 := by
    intro p hp
    have h₁ : p.1 ≤ u+δ := hp.1.2.2
    have h₂ : a-δ ≤ p.2 := hp.2.1
    dsimp [δ] at h₁ h₂
    linarith only [hu.2,h₁,h₂]
  have hSub : Q ⊆ G := fun p hp =>
    ⟨hp.1.1.1.1,hp.1.1.1.2.1,(hOff p hp).le,hp.2.2.trans hp.1.1.1.2.2.2⟩
  have hQ := (Ode4.bn08_rectangle_calculus hI ordConnected_Icc hIn hJn).1
  have hRpos : ∀ p ∈ Q, 0 < r p := by
    intro p hp
    have h := hData.1 p (hSub hp)
    exact lt_of_le_of_ne h.1 (fun hz => (hOff p hp).ne (h.2.mp hz.symm))
  have hS := isDoubleNullSolution_mono hs hSub hQ
  have hTop := Ode4.bn08_top_solution_transport hI ordConnected_Icc hIn hJn hS le_rfl hRpos
    (u,a) ⟨huI,haJ⟩
  have hnear : I ∈ 𝓝[ray] u := by
    have hIcc : Icc (u-δ) (u+δ) ∈ 𝓝 u :=
      Icc_mem_nhds (by linarith only [hδ]) (by linarith only [hδ])
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hIcc)
  have transport {f : ℝ × ℝ → ℝ} {d : ℝ} (hf : ContDiffOn ℝ 3 f G)
      (h : HasDerivWithinAt (fun t => ((partialV Q)^[3] f) (t,a)) d I u) :
      HasDerivWithinAt (fun t => ((partialV G)^[3] f) (t,a)) d ray u := by
    apply (h.congr_of_mem ?_ huI).mono_of_mem_nhdsWithin hnear
    intro t ht
    exact (NonColl.mainNoncollapsing_iteratedDirectionRestrict hSub hQ hs.2.1
      (0,1) 3 hf (show (t,a) ∈ Q from ⟨ht,haJ⟩)).symm
  exact ⟨_,_,transport hs.2.2.2.2.1 hTop.1,
    transport (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) hTop.2.1⟩

end CriticalCollapse.FrontierSeam
