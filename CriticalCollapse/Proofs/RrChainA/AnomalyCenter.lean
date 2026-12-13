module

public import CriticalCollapse.Proofs.RrChainA.Anomaly
public import CriticalCollapse.Proofs.Ria279.C3RadiusIdentity
public import CriticalCollapse.Proofs.Ria279.LapseCentreFull

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Ri211 Riabc272 Ria279 DoubleNull

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L20–26):
the source centre data and equations force the exact second and third outgoing
radius jets. The nonzero third jet, and hence the second anomaly, comes from
Lambda rather than from a Garfinkle approximation. -/
theorem rrF1H_centerRadiusJets {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ)
    {t : ℝ} (ht : (t,t) ∈ regionK (c^2) K uIn) :
    partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r) (t,t) = 0 ∧
    partialV (regionK (c^2) K uIn)
      (partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r)) (t,t) = |Λ|/4 := by
  let D := regionK (c^2) K uIn
  have hdata := hd.2 (t,t) ht rfl
  have hr0 : r (t,t) = 0 := (hd.1 (t,t) ht).2.mpr rfl
  have hΩ0 : Ω (t,t) = 1 := hdata.2.2.2.2.1
  have hΩ1 : partialV D Ω (t,t) = 0 := hdata.2.2.2.2.2.2
  have hφ : partialU D φ (t,t) = partialV D φ (t,t) :=
    hdata.2.2.1.trans hdata.2.2.2.1.symm
  have hlog : partialV D (fun q => Real.log (Ω q)) (t,t) = 0 := by
    rw [GT03.partialV_log (hs.2.1 _ ht) (hs.2.2.1.differentiableOn (by norm_num) _ ht)
      (hs.2.2.2.2.2.1 _ ht).ne',hΩ0,hΩ1]
    norm_num
  have hc := (BPIds2.gt04_constraints_of_ray hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) (hs.2.2.1.of_le (by norm_num)) ht
    (hs.2.2.2.2.2.1 _ ht) (hs.2.2.2.2.2.2 _ ht).2.2.2.1
    (hs.2.2.2.2.2.2 _ ht).2.2.2.2).2
  dsimp only [GT03.constraintV] at hc
  have hr2 : partialV D (partialV D r) (t,t) = 0 := by
    rw [hr0,hlog] at hc
    linarith only [hc]
  have hlog2 := ribLapse2_centre_full hΛ hK huIn hP1 hs
    (fun s hs' => ⟨(hd.2 (s,s) hs' rfl).2.2.2.2.1,
      (hd.2 (s,s) hs' rfl).2.2.2.2.2.2⟩) t ht
  have hr3 := ribC3r_rayDerivative hs ht
  dsimp only at hr3
  rw [hr0,hr2,hlog2,hφ,hdata.1] at hr3
  exact ⟨hr2,by nlinarith only [hr3]⟩

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L20–26): the signed
first anomaly is zero and the second anomaly is exactly epsilon(2-epsilon)
|Lambda|/2 at the centre, using the actual frozen radius derivatives. -/
theorem rrF1H_centerAnomalies {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ)
    {t : ℝ} (ht : (t,t) ∈ regionK (c^2) K uIn) (eps : ℝ) :
    let D := regionK (c^2) K uIn
    eps*(2-eps)*(partialV D (partialV D r) (t,t)/partialV D r (t,t)) = 0 ∧
    eps*(2-eps)*(partialV D (partialV D (partialV D r)) (t,t)/partialV D r (t,t)-
      (partialV D (partialV D r) (t,t)/partialV D r (t,t))^2) = eps*(2-eps)*|Λ|/2 := by
  intro D
  obtain ⟨hr2,hr3⟩ := rrF1H_centerRadiusJets hΛ hK huIn hP1 hs hd ht
  change partialV D (partialV D r) (t,t) = 0 at hr2
  change partialV D (partialV D (partialV D r)) (t,t) = |Λ|/4 at hr3
  have hrv := (hd.2 (t,t) ht rfl).1
  change partialV D r (t,t) = 1/2 at hrv
  rw [hr2,hr3,hrv]
  constructor <;> ring

end CriticalCollapse.RrChainA
