module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripGeometry
public import CriticalCollapse.Proofs.O2Chain.StripGeometry

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a4-dvr,
RR-O2 §0 (F-a), §5.4: the actual first-strip image satisfies
`|V|^(2n) ≤ |u| ≤ 1` after a cone cutoff fixed before epsilon.
Both coordinate signs and the upper bound on `|V|` are derived. -/
theorem firstStripV_powerGeometry
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hcn : c^2 = 1-1/(2*(n : ℝ))) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1/2 : ℝ),
      ∀ p ∈ firstStripV n c Λ uIn ε,
        p.1 < 0 ∧ p.2 < 0 ∧ 0 < |p.1| ∧ |p.1| ≤ 1 ∧
          0 < |p.2| ∧ |p.2| ≤ 1 ∧ |p.2|^(2*(n : ℝ)) ≤ |p.1| := by
  obtain ⟨U,hU,hgeo⟩ := O2Chain.o2C2w_stripGeometry n hn c Λ hΛ hcn
  refine ⟨U,hU,?_⟩
  intro uIn huIn ε hε p hp
  obtain ⟨q,hq,rfl⟩ := hp
  have hu : q.1 < 0 := hq.1.2.1.trans_lt (Elem.uEps_neg hε.1)
  have hq' : q ∈ O2Chain.firstStrip c Λ uIn ε := by
    refine ⟨hq.1.1,hu,?_,?_⟩
    · simpa only [Eps290.vCurveEps_eq_vCurve, NCData.cEps] using hq.1.2.2.1
    · have hh : q.2 ≤ NCData.vCurveEps c Λ ε (Elem.uEps ε) := hq.2
      simpa only [Eps290.vCurveEps_eq_vCurve, NCData.cEps] using hh
  obtain ⟨_,hv,hvu,hu1⟩ := hgeo uIn huIn ε hε q hq'
  have hv0 : 0 < |q.2| := abs_pos.mpr hv.ne
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hVabs : |B0.b0Vchart n q.2| = |q.2|^(1/(2*(n : ℝ))) := by
    rw [B0.b0Vchart, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
  have hVpow : |B0.b0Vchart n q.2|^(2*(n : ℝ)) = |q.2| := by
    rw [hVabs, ← Real.rpow_mul hv0.le]
    have he : (1/(2*(n : ℝ)))*(2*(n : ℝ)) = 1 := by field_simp
    rw [he,Real.rpow_one]
  refine ⟨hu,B0.b0Vchart_neg hv,abs_pos.mpr hu.ne,hu1,?_,?_,?_⟩
  · exact abs_pos.mpr (B0.b0Vchart_neg hv).ne
  · change |B0.b0Vchart n q.2| ≤ 1
    rw [hVabs]
    exact Real.rpow_le_one hv0.le (hvu.trans hu1) (by positivity)
  · simpa only [B0.toUV, hVpow] using hvu

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a4-dvr,
RR-O2 §0 and §5.3: the actual `u_epsilon` boundary bounds
`epsilon ell_u` uniformly, including both strip edges. -/
theorem firstStripV_epsilonLogCap {n : ℕ} {c Λ uIn ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ firstStripV n c Λ uIn ε) :
    ε*(1+Real.log (1/|p.1|)) ≤ 1+Real.log 2 := by
  obtain ⟨q,hq,rfl⟩ := hp
  have hu : q.1 < 0 := hq.1.2.1.trans_lt (Elem.uEps_neg hε)
  have hle : |Elem.uEps ε| ≤ |q.1| := by
    rw [abs_of_neg (Elem.uEps_neg hε), abs_of_neg hu]
    linarith [hq.1.2.1]
  have hlog := Real.log_le_log (one_div_pos.mpr (abs_pos.mpr hu.ne))
    (one_div_le_one_div_of_le (abs_pos.mpr (Elem.uEps_neg hε).ne) hle)
  have hcap : ε*Real.log (1/|Elem.uEps ε|) = Real.log 2 := by
    rw [Elem.abs_uEps,one_div,Real.log_inv,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp
  change ε*(1+Real.log (1/|q.1|)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hlog hε.le]

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a4-dvr,
RR-O2 §5.4: F-a converts the small incoming power loss in BOTH
terms of the background outgoing-radius bound to the printed weights. -/
theorem firstStrip_twoScaleLoss (n : ℕ) (hn : 4 ≤ n) (x y q η : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hyx : y^(2*(n : ℝ)) ≤ x) (hη : 0 ≤ η) :
    (x^(q+2)+y^(2*(n : ℝ)-1))*x^(-(η/(40*(n : ℝ)))) ≤
      x^(q+2-η)+y^(2*(n : ℝ)-1-η) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let θ := η/(40*(n : ℝ))
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have hte : θ ≤ η := by
    dsimp [θ]
    apply (div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).mpr
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h2te : 2*(n : ℝ)*θ ≤ η := by
    dsimp [θ]
    have he : 2*(n : ℝ)*(η/(40*(n : ℝ))) = η/20 := by field_simp; ring
    rw [he]
    linarith
  have hxy : x^(-θ) ≤ y^(-η) := by
    calc
      _ ≤ (y^(2*(n : ℝ)))^(-θ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy _) hyx (neg_nonpos.mpr ht)
      _ = y^(-(2*(n : ℝ)*θ)) := by rw [← Real.rpow_mul hy.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hfirst : x^(q+2-θ) ≤ x^(q+2-η) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  calc
    _ = x^(q+2-θ)+y^(2*(n : ℝ)-1)*x^(-θ) := by
      rw [add_mul, ← Real.rpow_add hx]
      simp only [sub_eq_add_neg,θ]
    _ ≤ x^(q+2-η)+y^(2*(n : ℝ)-1)*y^(-η) := by
      exact add_le_add hfirst (mul_le_mul_of_nonneg_left hxy (by positivity))
    _ = _ := by rw [← Real.rpow_add hy]; simp only [sub_eq_add_neg]

end CriticalCollapse.EpsChainB
