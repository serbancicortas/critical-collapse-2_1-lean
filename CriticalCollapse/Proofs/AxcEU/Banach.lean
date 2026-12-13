module

public import CriticalCollapse.Proofs.AxcEU.WeightedSpace

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.330):
Banach's theorem applies to the closed source ball with the equivalent
weighted norm. This general analysis lemma records precisely its self-map
and contraction inputs; the source application below proves both inputs. -/
theorem weightedBanach {η μ PiBound G : ℝ} (hμ : 0 < μ)
    (hP : 0 ≤ PiBound) (hG : 0 ≤ G)
    (F : ∀ U : Input η, InBall PiBound G U → Input η)
    (hself : ∀ U hU, InBall PiBound G (F U hU))
    (hcontr : ∀ U V hU hV,
      inputDistance μ (F U hU) (F V hV) ≤ (3 / 4) * inputDistance μ U V) :
    ∃ U : Input η, ∃ hU : InBall PiBound G U,
      F U hU = U ∧ ∀ V hV, F V hV = V → V = U := by
  let S := WeightedBall (η := η) μ PiBound G
  let : CompleteSpace S := weightedBall_closed.isComplete.completeSpace_coe
  let W₀ : S := ⟨(0, 0, 0), by
    change ‖(0 : Field η)‖ ≤ PiBound ∧ ‖(0 : Field η)‖ ≤ μ * G ∧ ‖(0 : Field η)‖ ≤ μ * G
    simpa only [norm_zero] using And.intro hP (And.intro (mul_nonneg hμ.le hG) (mul_nonneg hμ.le hG))⟩
  let : Nonempty S := ⟨W₀⟩
  let T : S → S := fun W =>
    ⟨encode μ (F (decode μ W.1) ((decode_mem_ball hμ W.1).mp W.2)),
      (encode_mem_ball hμ _).mpr (hself _ _)⟩
  have hd (W Z : S) : dist W Z = inputDistance μ (decode μ W.1) (decode μ Z.1) := by
    change dist W.1 Z.1 = _
    rw [← dist_encode hμ, encode_decode hμ, encode_decode hμ]
  have hc : ContractingWith (3 / 4 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro W Z
    change dist (encode μ (F _ _)) (encode μ (F _ _)) ≤ _
    rw [dist_encode hμ, hd]
    exact hcontr _ _ _ _
  let W : S := hc.fixedPoint T
  have hW : T W = W := hc.fixedPoint_isFixedPt
  let U := decode μ W.1
  have hU : InBall PiBound G U := (decode_mem_ball hμ W.1).mp W.2
  have hFU : F U hU = U := by
    have hh := congrArg (fun Z : S => decode μ Z.1) hW
    simpa only [T, decode_encode hμ] using hh
  refine ⟨U, hU, hFU, ?_⟩
  intro V hV hFV
  have h := hcontr V U hV hU
  rw [hFV, hFU] at h
  have hn : 0 ≤ inputDistance μ V U := by rw [← dist_encode hμ]; exact dist_nonneg
  exact inputDistance_eq_zero hμ (by linarith)

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 steps 1-5,
L.299-L.330): the actual joint reduced map has exactly one fixed point
on the source ball, for every positive size at most the explicit cutoff.
Only H-E and Lambda<0 are hypotheses. -/
theorem gtAxcExistence_fixedPoint {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)) :
    let hG := existenceG_pos he.a_pos he.b_pos (by linarith [he.bound_one]) hΛ
    ∃ U : Input η, ∃ hU : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U,
      phiAtSize he hη hG Λ hsmall U hU = U ∧
      ∀ V hV, phiAtSize he hη hG Λ hsmall V hV = V → V = U := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hP := existencePi_pos he.a_pos he.b_pos hE
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  have hμ := normWeight_pos hE
    ((by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)) hP.le
  exact weightedBanach hμ hP.le hG.le (phiAtSize he hη hG Λ hsmall)
    (fun U hU => gtAxcLipschitz_maps_ball he hΛ hη hsmall U hU)
    (fun U V hU hV => gtAxcLipschitz he hΛ hη hsmall U V hU hV)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 steps 2-3,
L.351-L.356): any two fixed points in a ball with arbitrary upper bounds
coincide. Neither input carries a regularity assumption beyond bounded
continuity off the corner. The IF-to-fixed-point bridge is separate. -/
theorem gtAxcUniqueness_fixedPoint {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hP : 0 < PiBound) (hG : 0 < G)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U V : Input η) (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hFU : phiAtSize he hη hG Λ hsmall U hU = U)
    (hFV : phiAtSize he hη hG Λ hsmall V hV = V) : U = V := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hμ := normWeight_pos hE
    ((by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)) hP.le
  have hc := gtAxcLipschitz_contraction he hΛ hη hP hG hsmall U V hU hV
  rw [hFU, hFV] at hc
  have hn : 0 ≤ inputDistance (normWeight E₀ (slopeGamma a b) PiBound) U V := by
    rw [← dist_encode hμ]; exact dist_nonneg
  exact inputDistance_eq_zero hμ (by linarith)

end CriticalCollapse.AxcEU
