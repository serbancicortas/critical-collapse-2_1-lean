module

public import CriticalCollapse.Proofs.AxcLip.MapEstimates

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.289,L.305):
the exact source cutoff implies the geometric and reconstruction smallness
conditions needed to define Phi as a bounded continuous map. -/
theorem etaL_admissible {η ηe a b E₀ L PiBound G : ℝ}
    (hE : 0 < E₀) (hG : 0 < G) (hη : 0 ≤ η)
    (hsmall : η ≤ etaL ηe a b E₀ L PiBound G) :
    η ≤ ηe ∧ η ≤ 1 ∧ (E₀ + G) * η ≤ (1 / 50) * min a b ∧ G * η ^ 2 ≤ 1 := by
  simp only [etaL, le_min_iff] at hsmall
  obtain ⟨hηe, hη1, hgeo, hGs, _, _, _, _⟩ := hsmall
  have hg := (le_div_iff₀ (add_pos hE hG)).1 hgeo
  have hsq := square_small_of_inv_sqrt hη hG hGs
  exact ⟨hηe, hη1, by simpa only [slopeMin, mul_comm] using hg, by nlinarith⟩

/-- The reduced map on B(Pi,G,eta) at an admissible source size,
CTMAIN-ORDER §B.4 L.299-L.301,L.325-L.330. Its proof arguments are only
H-E, ball membership and the exact source cutoff. -/
noncomputable def phiAtSize {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hG : 0 < G) (Λ : ℝ)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U : Input η) (hU : InBall PiBound G U) : Input η :=
  let hs := etaL_admissible (by linarith [he.bound_one]) hG hη.le hsmall
  reducedPhi he hη hs.1 Λ U hU hs.2.2.1 hs.2.1 hs.2.2.2

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 5, L.325-L.330):
for arbitrary positive upper bounds Pi,G, the actual reduced map is a
3/4 contraction in N=max(d_P,mu d_r,mu d_omega), with precisely the source
weight and cutoff. No analytic proof step is included in the assumptions. -/
theorem gtAxcLipschitz_contraction {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hPi : 0 < PiBound) (hG : 0 < G)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U V : Input η) (hU : InBall PiBound G U) (hV : InBall PiBound G V) :
    inputDistance (normWeight E₀ (slopeGamma a b) PiBound)
      (phiAtSize he hη hG Λ hsmall U hU) (phiAtSize he hη hG Λ hsmall V hV) ≤
      (3 / 4) * inputDistance (normWeight E₀ (slopeGamma a b) PiBound) U V := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hL : 0 < |Λ| := abs_pos.mpr (ne_of_lt hΛ)
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  have hm : 0 < slopeMin a b := lt_min he.a_pos he.b_pos
  have he0 : 0 ≤ expBound E₀ := Real.exp_nonneg _
  have hC := transportConstant_pos hE hγ hPi.le
  have hμ := normWeight_pos hE hγ hPi.le
  have hs := etaL_admissible hE hG hη.le hsmall
  have hc := etaL_contraction_coefficients he.a_pos he.b_pos hE hL hPi hη.le hsmall
  have ht := gtAxcLipschitz_component_estimates (Λ := Λ) he hη hs.1 U V hU hV hs.2.2.1 hs.2.1 hs.2.2.2
  have hsum : 0 < qBound E₀ (slopeGamma a b) PiBound + 2 * slopeGamma a b * PiBound := by
    unfold qBound
    positivity
  have hA : normWeight E₀ (slopeGamma a b) PiBound *
      (qBound E₀ (slopeGamma a b) PiBound + 2 * slopeGamma a b * PiBound) ≤ 1 / 12 := by
    simpa only [normWeight] using (gtAxcLipschitz_weight_choice hsum).le
  have ha := he.a_pos
  have hb := he.b_pos
  have hη0 := hη.le
  have h := gtAxcLipschitz_weighted_arithmetic hμ (norm_nonneg (U.p - V.p))
    (by positivity) (by unfold qBound; positivity) (by positivity) (by positivity) (by positivity)
    ht.1 ht.2.1 ht.2.2 hc.1 hA hc.2.1 hc.2.2.1 hc.2.2.2
  simpa only [inputDistance, phiAtSize] using h

/-- The source's scalar ball radius, CTMAIN-ORDER §B.4 constant order L.286. -/
noncomputable def existencePi (a b E₀ : ℝ) : ℝ := scalarBound E₀ (slopeGamma a b)

/-- The source's mixed-source ball radius, CTMAIN-ORDER §B.4 L.287. -/
noncomputable def existenceG (a b E₀ Λ : ℝ) : ℝ :=
  sourceBound a b E₀ |Λ| (slopeGamma a b) (existencePi a b E₀)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.286):
the source's chosen scalar bound is positive. -/
theorem existencePi_pos {a b E₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hE : 0 < E₀) :
    0 < existencePi a b E₀ := by
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le ha hb)
  unfold existencePi scalarBound
  positivity

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.287):
the source's chosen mixed-source bound is positive. -/
theorem existenceG_pos {a b E₀ Λ : ℝ} (ha : 0 < a) (hb : 0 < b) (hE : 0 < E₀)
    (hΛ : Λ < 0) : 0 < existenceG a b E₀ Λ := by
  have hP := existencePi_pos ha hb hE
  have hL : 0 < |Λ| := abs_pos.mpr (ne_of_lt hΛ)
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le ha hb)
  unfold existenceG sourceBound qBound expBound
  positivity

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 steps 2,4,5,
L.305-L.330): on the source's chosen ball, the actual reduced map is a
3/4 contraction with the prescribed weight and side-length cutoff. -/
theorem gtAxcLipschitz {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ))
    (U V : Input η)
    (hU : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U)
    (hV : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) V) :
    let hG := existenceG_pos he.a_pos he.b_pos (by linarith [he.bound_one]) hΛ
    inputDistance (normWeight E₀ (slopeGamma a b) (existencePi a b E₀))
      (phiAtSize he hη hG Λ hsmall U hU) (phiAtSize he hη hG Λ hsmall V hV) ≤
      (3 / 4) * inputDistance (normWeight E₀ (slopeGamma a b) (existencePi a b E₀)) U V := by
  exact gtAxcLipschitz_contraction he hΛ hη
    (existencePi_pos he.a_pos he.b_pos (by linarith [he.bound_one]))
    (existenceG_pos he.a_pos he.b_pos (by linarith [he.bound_one]) hΛ) hsmall U V hU hV

end CriticalCollapse.AxcLip
