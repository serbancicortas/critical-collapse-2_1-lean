module

public import CriticalCollapse.Proofs.RrChainB.CForcingStep

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory NCData Elem DoubleNull

/-- Graph node RR-63-C, Step C2 (P63-65-RERUNS section 3.3):
the good-sign energy inequality, cubic bootstrap term and all three
forcing kernels give the source-weighted improvement inequality. All
integration and source-region small weights are proved inside this
analytic bootstrap step. The coefficient, forcing and bootstrap inputs
are explicit analytic suppliers; this is not a complete node export. -/
theorem rr63C_bootstrapEnergyStep {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ CS > 0, ∃ CL > 0, ∃ CP > 0, ∀ c theta eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ))) →
      0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Lambda eps,
      ∀ R K B M : ℝ, 0 ≤ R → R ≤ |p.1| → p.2-p.1 ≤ 4*R →
        0 ≤ K → 0 ≤ B → 0 ≤ M →
      ∀ (D : Set (ℝ × ℝ)) (f rE F : ℝ × ℝ → ℝ),
        UniqueDiffOn ℝ D → ContDiffOn ℝ 2 f D →
        deltaTriangle (uEps eps) p ⊆ D →
        (∀ s ∈ Icc p.1 (min p.2 (uEps eps)),
          partialU D f (s,s) = 0 ∧ partialV D f (s,s) = 0) →
        (∀ t ∈ Icc (uEps eps) p.2, partialV D f (uEps eps,t) = 0) →
        (∀ q ∈ deltaTriangle (uEps eps) p,
          2*rE q*partialU D (partialV D f) q+
            partialU D rE q*partialV D f q+partialV D rE q*partialU D f q = F q) →
        (∀ q ∈ deltaTriangle (uEps eps) p, q.1 < q.2 → 0 < rE q) →
        (∀ q ∈ deltaTriangle (uEps eps) p, q.1 < q.2 →
          2*(|partialV D rE q-1/2|+|partialU D rE q+1/2|)/rE q ≤
            K*R*|p.1/p.2|^(c^2)) →
        (∀ q ∈ deltaTriangle (uEps eps) p, q.1 < q.2 →
          (F q)^2/rE q ≤ 6*B^2*eps^2*(R*(|q.1| * |q.2|⁻¹)+
            R^3*(|q.1|^(2*c^2+2*theta-2)*|q.2|^(-2*c^2-2*theta)))) →
        (∀ q ∈ deltaTriangle (uEps eps) p,
          deltaEnergy D f (uEps eps) q ≤ M*eps^2*R*
            |p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta)) →
        deltaEnergy D f (uEps eps) p ≤
          eps^2*R*|p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta)*
            (8*K*CS*M*|uIn|^(2-c^2*(c^2+1))+
              6*B^2*(CL*theta⁻¹+CP*|uIn|^(theta/(n : ℝ)))) := by
  obtain ⟨CS,hCS,HS⟩ := rr63Dc2I2_actualSmallWeight hn hLambda
  obtain ⟨CL,hCL,CP,hCP,HF⟩ := rr63C_actualForcingMajorantIntegral hn hLambda
  refine ⟨CS,hCS,CL,hCL,CP,hCP,?_⟩
  intro c theta eps uIn hc ht he0 he16 huIn p hp R K B M hR hRU hgap hK hB hM
    D f rE F hD hf hsub hcentre hcone hw hrE hcoef hF hE
  let beta := 2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta
  let L := K*R*|p.1/p.2|^(c^2)
  let G := fun q : ℝ × ℝ => 6*B^2*eps^2*(R*(|q.1| * |q.2|⁻¹)+
    R^3*(|q.1|^(2*c^2+2*theta-2)*|q.2|^(-2*c^2-2*theta)))
  let W := eps^2*R*|p.1|^beta
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he0.le he16).2.2.2.1])
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce hu)
  have hG : ContinuousOn G (deltaTriangle (uEps eps) p) := by
    apply ContinuousOn.const_mul
    apply ContinuousOn.add
    · apply ContinuousOn.const_mul
      apply ContinuousOn.mul continuous_fst.abs.continuousOn
      exact continuous_snd.abs.continuousOn.inv₀ fun q hq =>
        (abs_pos.mpr (hq.2.2.2.trans_lt hv).ne).ne'
    · apply ContinuousOn.const_mul
      apply ContinuousOn.mul
      · exact continuous_fst.abs.continuousOn.rpow_const fun q hq =>
          Or.inl (abs_pos.mpr (hq.2.2.1.trans_lt (hq.2.2.2.trans_lt hv)).ne).ne'
      · exact continuous_snd.abs.continuousOn.rpow_const fun q hq =>
          Or.inl (abs_pos.mpr (hq.2.2.2.trans_lt hv).ne).ne'
  have HI := rr63C_truncatedEnergyInequality hD hf hp.2.2.1 hp.2.1 hsub hcentre hcone hw hrE
    hcoef hG (fun q _ => by dsimp [G]; positivity) hF
  have hdens : ContinuousOn (fun q => (partialV D f q)^2+(partialU D f q)^2)
      (deltaTriangle (uEps eps) p) :=
    (((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).add
      ((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2)).mono hsub
  have Hsplit := rr63C_truncatedIntegralAdd hp.2.2.1 hp.2.1 (hdens.const_mul L) hG
  rw [Hsplit] at HI
  simp_rw [intervalIntegral.integral_const_mul] at HI
  have HD := rr63C_truncatedDensityBound hD hf hp.2.2.1 hp.2.1 hsub hE
  have HD' := mul_le_mul_of_nonneg_left HD hL
  have HR := HS c eps uIn hc he0 he16 huIn p hp R hR hRU
  have HC : L*(2*(p.2-p.1)*(M*eps^2*R*|p.1|^beta)) ≤
      8*K*CS*M*|uIn|^(2-c^2*(c^2+1))*W := by
    calc
      _ ≤ L*(2*(4*R)*(M*eps^2*R*|p.1|^beta)) := by gcongr
      _ = 8*K*(R^2*|p.1/p.2|^(c^2))*M*W := by dsimp [L,W]; ring
      _ ≤ 8*K*(CS*|uIn|^(2-c^2*(c^2+1)))*M*W := by gcongr
      _ = _ := by ring
  have HG := HF c theta eps uIn hc ht he0 he16 huIn p hp R B hR hRU hB
  change (∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2, G (s,t)) ≤ _ at HG
  change deltaEnergy D f (uEps eps) p ≤ W*(8*K*CS*M*|uIn|^(2-c^2*(c^2+1))+
    6*B^2*(CL*theta⁻¹+CP*|uIn|^(theta/(n : ℝ))))
  dsimp only [L,beta,W] at *
  nlinarith only [HI,HD',HC,HG]

/-- Graph node RR-63-C, Step C2 and correction C8,
P63-65-RERUNS section 3.3: after the radius constant is fixed, choose the
energy bootstrap constant before the cone. This choice gives the strict
half improvement and has no dependence on the logarithmic bootstrap
constant or on a qualitative Taylor bound. -/
theorem rr63C_energyBootstrapConstant {B CL CP theta : ℝ}
    (hCL : 0 ≤ CL) (hCP : 0 ≤ CP) (ht : 0 < theta) (ht1 : theta ≤ 1) :
    ∃ M > 0, ∀ Q k : ℝ, Q ≤ 1 → k ≤ 1/4 →
      k*M+6*B^2*(CL*theta⁻¹+CP*Q) ≤ M/2 := by
  let M := 24*(1+B^2)*(CL+CP+1)*theta⁻¹^2
  have hi : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
  have hi0 : 0 ≤ theta⁻¹ := (inv_pos.mpr ht).le
  have hi2 : theta⁻¹ ≤ theta⁻¹^2 := by nlinarith only [hi]
  have hi12 : 1 ≤ theta⁻¹^2 := by nlinarith only [hi]
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro Q k hQ hk
  have H1 := mul_le_mul_of_nonneg_left hi2 hCL
  have H2 := mul_le_mul_of_nonneg_left hQ hCP
  have H3 := mul_le_mul_of_nonneg_left hi12 hCP
  have Hforce : 6*B^2*(CL*theta⁻¹+CP*Q) ≤ M/4 := by
    have H := mul_le_mul_of_nonneg_left (show CL*theta⁻¹+CP*Q ≤
        (CL+CP)*theta⁻¹^2 by nlinarith only [H1,H2,H3]) (show 0 ≤ 6*B^2 by positivity)
    have HB : B^2*(CL+CP) ≤ (1+B^2)*(CL+CP+1) := by
      nlinarith only [hCL,hCP,sq_nonneg B]
    have HB' := mul_le_mul_of_nonneg_right HB (sq_nonneg theta⁻¹)
    dsimp only [M]
    nlinarith only [H,HB']
  have Hcoef := mul_le_mul_of_nonneg_right hk hM.le
  linarith only [Hforce,Hcoef]

end CriticalCollapse.RrChainB
