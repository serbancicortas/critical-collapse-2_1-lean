module

public import CriticalCollapse.Proofs.AxcLip.Theorem
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip Set

/-- The product Banach space in CTMAIN-ORDER §B.4 L.330, in coordinates
`(P, mu*g_r, mu*g_omega)`. Its ordinary product distance is exactly N. -/
abbrev WeightedTriple (η : ℝ) := Field η × Field η × Field η

/-- The change of coordinates implementing the weighted norm N,
CTMAIN-ORDER §B.4 L.325-L.330. -/
noncomputable def encode {η : ℝ} (μ : ℝ) (U : Input η) : WeightedTriple η :=
  (U.p, μ • U.gr, μ • U.gω)

/-- Inverse change of coordinates for the weighted Banach space,
CTMAIN-ORDER §B.4 L.325-L.330. -/
noncomputable def decode {η : ℝ} (μ : ℝ) (W : WeightedTriple η) : Input η :=
  ⟨μ⁻¹ • W.2.1, μ⁻¹ • W.2.2, W.1⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.330):
the weighted coordinate maps are inverse for a positive weight. -/
theorem decode_encode {η μ : ℝ} (hμ : 0 < μ) (U : Input η) :
    decode μ (encode μ U) = U := by
  cases U
  simp [decode, encode, smul_smul, ne_of_gt hμ]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.330):
the weighted coordinate maps are inverse for a positive weight. -/
theorem encode_decode {η μ : ℝ} (hμ : 0 < μ) (W : WeightedTriple η) :
    encode μ (decode μ W) = W := by
  rcases W with ⟨p, gr, gω⟩
  simp [decode, encode, smul_smul, ne_of_gt hμ]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.325-L.330):
the product distance in the scaled coordinates is the source distance N. -/
theorem dist_encode {η μ : ℝ} (hμ : 0 < μ) (U V : Input η) :
    dist (encode μ U) (encode μ V) = inputDistance μ U V := by
  change max (dist U.p V.p) (max (dist (μ • U.gr) (μ • V.gr))
    (dist (μ • U.gω) (μ • V.gω))) = _
  simp only [dist_eq_norm, inputDistance, weightedMax]
  rw [← smul_sub μ U.gr V.gr, ← smul_sub μ U.gω V.gω, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hμ]

/-- The source ball in scaled coordinates, CTMAIN-ORDER §B.4 L.292,L.330.
No continuity or completeness assumptions are added to the source bounds. -/
def WeightedBall {η : ℝ} (μ PiBound G : ℝ) : Set (WeightedTriple η) :=
  {W | ‖W.1‖ ≤ PiBound ∧ ‖W.2.1‖ ≤ μ * G ∧ ‖W.2.2‖ ≤ μ * G}

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.330):
the scaled ball is closed in the complete product space. -/
theorem weightedBall_closed {η μ PiBound G : ℝ} :
    IsClosed (WeightedBall (η := η) μ PiBound G) := by
  exact (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le (continuous_fst.comp continuous_snd).norm continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const))

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.330):
scaling takes exactly the original source ball to the closed product ball. -/
theorem encode_mem_ball {η μ PiBound G : ℝ} (hμ : 0 < μ) (U : Input η) :
    encode μ U ∈ WeightedBall μ PiBound G ↔ InBall PiBound G U := by
  simp only [WeightedBall, mem_ofPred_eq, encode, norm_smul, Real.norm_eq_abs,
    abs_of_pos hμ, mul_le_mul_iff_right₀ hμ, InBall]
  tauto

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.330):
decoding a point of the closed product ball preserves every source bound. -/
theorem decode_mem_ball {η μ PiBound G : ℝ} (hμ : 0 < μ)
    (W : WeightedTriple η) : W ∈ WeightedBall μ PiBound G ↔ InBall PiBound G (decode μ W) := by
  rw [← encode_mem_ball hμ, encode_decode hμ]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.355-L.356):
zero weighted distance implies equality of all three genuine fields. -/
theorem inputDistance_eq_zero {η μ : ℝ} (hμ : 0 < μ) {U V : Input η}
    (h : inputDistance μ U V = 0) : U = V := by
  have he : encode μ U = encode μ V := dist_eq_zero.mp ((dist_encode hμ U V).trans h)
  simpa only [decode_encode hμ] using congrArg (decode μ) he

end CriticalCollapse.AxcEU
