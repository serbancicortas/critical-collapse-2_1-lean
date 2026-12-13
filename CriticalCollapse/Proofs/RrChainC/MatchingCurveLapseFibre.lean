module

public import CriticalCollapse.Proofs.RrChainC.MatchingConeSignedPowerRemainder
public import CriticalCollapse.Proofs.RrChainC.MatchingConeLeftPowerRemainder
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveLapseLeading
public import CriticalCollapse.Proofs.RrChainC.CurveLapseNormalization

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set RrChainB GammaCe

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2).
The genuine anomaly-subtracted log lapse on either closed smooth-side
fibre has the prescribed first and second weights, and its third jet
has the exact Garfinkle leading term. A fibre ending at the anomaly seam
uses the left derivatives; the right fibre starts at the seam. -/
theorem rrF1T2_matchingCurveLapseFibre
    {a z eps Λ m N c lo hi u C : ℝ} {G : Set (ℝ × ℝ)}
    (D : NonCollapsingSolutionData a z eps Λ)
    (ha : a < 0) (hz : z < 0) (hhi : hi ≤ z) (hlohi : lo < hi) (hulo : u ≤ lo)
    (hSide : hi ≤ a ∨ a ≤ lo)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hIndex : 2*m*c^2 = 2*m-1)
    (hu1 : |u| ≤ 1) (hhi1 : |hi| ≤ 1) (hC : 0 ≤ C)
    (hG : UniqueDiffOn ℝ G) (hG0 : G ⊆ GarfExact.D0)
    (hΩ : ∀ p ∈ G, 0 < D.OmegaEpsSq p)
    (hLapse : ContDiffOn ℝ 3 (Rij276.logLapseError D.OmegaEpsSq c) G)
    (hFibre : ∀ v ∈ Icc lo hi, (u,v) ∈ G) :
    let V := fun v : ℝ => -|v|^(1/(2*m))
    let I := Icc a z
    let J := Icc (V lo) (V hi)
    let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
    let v := outgoingPowerInverse m
    let E := fun t => if V a < t then H (v t) else H (v (V a))
    let L := fun t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E t))
    let ell := Rij276.logLapseError D.OmegaEpsSq c
    let h₁ := fun t => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,t) /
        partialV D.domain D.radius (a,t))
    let h₂ := fun t => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,t) /
        partialV D.domain D.radius (a,t) -
        (partialV D.domain (partialV D.domain D.radius) (a,t) /
          partialV D.domain D.radius (a,t))^2)
    let h₃ := derivWithin h₂ I
    let p := (u,hi)
    let e₁ := partialV G ell p - (if a < hi then h₁ hi else 0)
    let e₂ := partialV G (partialV G ell) p - (if a < hi then h₂ hi else 0)
    let e₃ := partialV G (partialV G (partialV G ell)) p - (if a < hi then h₃ hi else 0)
    let W := -V hi
    let j₁ := 2*m*W^(2*m-1)
    let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
    let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
    |j₁*e₁| ≤ C*W^m →
    |j₂*e₁+j₁^2*e₂| ≤ C*W^(m-1) →
    |j₃*e₁+3*j₁*j₂*e₂+j₁^3*e₃| ≤ C*W^(m-2) →
    ContDiffOn ℝ 3 L J ∧
    |derivWithin L J (V hi)| ≤ (4*N+C)*|u|^(-1/2:ℝ)*W^(m-1) ∧
    |iteratedDerivWithin 2 L J (V hi)| ≤ (4*(2*N)^2+C)*|u|^(-1/2:ℝ)*W^(m-2) ∧
    |iteratedDerivWithin 3 L J (V hi) -
      4*c^2*iteratedDerivWithin 3 (fun t => Real.log (1+|t|^m*|u|^(-1/2:ℝ))) J (V hi)| ≤
      C*W^(m-2) := by
  intro V I J H v E L ell h₁ h₂ h₃ p e₁ e₂ e₃ W j₁ j₂ j₃ hB₁ hB₂ hB₃
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hhi0 := hhi.trans_lt hz
  have hlo0 := hlohi.trans hhi0
  have hVhi : V hi < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hhi0.ne) _)
  have hVlo : V lo < V hi := by
    apply neg_lt_neg
    rw [abs_of_neg hlo0,abs_of_neg hhi0]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hhi0.le) (neg_lt_neg hlohi) (by positivity)
  have hvhi : v (V hi) = hi := rrF1ChDef_powerInverse_left hm0 hhi0
  have hvlo : v (V lo) = lo := rrF1ChDef_powerInverse_left hm0 hlo0
  have hva : v (V a) = a := rrF1ChDef_powerInverse_left hm0 ha
  have hNeg t (ht : t ∈ J) : t < 0 := ht.2.trans_lt hVhi
  have hMono := (rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn
  have hvMap t (ht : t ∈ J) : v t ∈ Icc lo hi :=
    ⟨hvlo ▸ hMono (hVlo.trans hVhi) (hNeg t ht) ht.1,hvhi ▸ hMono (hNeg t ht) hVhi ht.2⟩
  let R := fun t => ell (u,v t)-E t
  have hEq : EqOn L (fun t =>
      Real.log (2*m*|t|^(2*m-1)*garfinkleOmega2 c (u,-|t|^(2*m))) + R t) J := by
    intro t ht
    have ht0 := hNeg t ht
    have hVa0 : V a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
    have hClip : V a < t ↔ a < v t := by
      calc
        V a < t ↔ v (V a) < v t :=
          ((rrF1ChDef_powerInverseGeometry hm0).2.lt_iff_lt hVa0 ht0).symm
        _ ↔ _ := by rw [hva]
    have hAt := rrF1T2_curveLapseNormalization (Ω := D.OmegaEpsSq) (H := H)
      (s := a) (u := u) (c := c) hm0 hG0 hΩ ⟨ht0,hFibre _ (hvMap t ht)⟩
    simpa only [L,R,E,ell,hva,hClip] using hAt
  have hAt : V hi ∈ J := ⟨hVlo.le,le_rfl⟩
  have hvhi' : outgoingPowerInverse m (-|hi|^(1/(2*m))) = hi := hvhi
  have hR : ContDiffOn ℝ 3 R J ∧
      derivWithin R J (V hi) = j₁*e₁ ∧
      iteratedDerivWithin 2 R J (V hi) = j₂*e₁+j₁^2*e₂ ∧
      iteratedDerivWithin 3 R J (V hi) = j₃*e₁+3*j₁*j₂*e₂+j₁^3*e₃ := by
    rcases hSide with hLeft | hRight
    · obtain ⟨hR,hJet⟩ := rrF1T2_matchingConeLeftPowerRemainder D ha hm0 hLeft
        hlohi hG hLapse hFibre
      refine ⟨hR,?_⟩
      have h := hJet (V hi) hAt
      simpa only [v,V,hvhi',e₁,e₂,e₃,p,ite_eq_right (not_lt_of_ge hLeft),sub_zero] using h
    · obtain ⟨hR,hJet⟩ := rrF1T2_matchingConeSignedPowerRemainder D hz hm0 hRight
        hhi hlohi hG hLapse hFibre
      have hOpen := hRight.trans_lt hlohi
      refine ⟨hR,?_⟩
      have h := hJet (V hi) hAt
      simpa only [v,V,hvhi',e₁,e₂,e₃,p,ite_eq_left hOpen] using h
  have hW : |V hi| = W := abs_of_neg hVhi
  obtain ⟨hR,hR₁,hR₂,hR₃⟩ := hR
  have out := rrF1T2_matchingCurveLapseLeading hulo hlohi hhi0 hm hmN hIndex hu1 hhi1 hC
    hR hEq (by rw [hR₁,hW]; exact hB₁) (by rw [hR₂,hW]; exact hB₂)
    (by rw [hR₃,hW]; exact hB₃)
  simpa only [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg hi) _),W,V,neg_neg] using out

end CriticalCollapse.RrChainC
