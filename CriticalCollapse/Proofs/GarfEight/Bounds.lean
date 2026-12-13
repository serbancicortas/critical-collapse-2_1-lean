module

public import CriticalCollapse.Proofs.GarfEight.Algebra
public import CriticalCollapse.Proofs.GarfEight.Weights

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- Graph node GARF-EIGHT (GARF-CLOSE L270-L304): the eight paper weights with
constants |c|,|c|,|c|/2,|c|/2,|c|/4,3|c|/4,c²,c², at every point including Gamma. -/
theorem garfEight_weightedBounds (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    WeightedBounds c |c| (c^2) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hu : p.1 ≤ 0 := le_trans hp.1 hp.2.le
  have hU (n : ℕ) : |p.1|^(-(n:ℝ)/2) = ((a p)^n)⁻¹ :=
    garfEight_halfPower p.1 hu n
  have hV (n : ℕ) : |p.2|^(-(n:ℝ)/2) = ((b p)^n)⁻¹ :=
    garfEight_halfPower p.2 hp.2.le n
  have hu1 : |p.1|^(-1:ℝ) = ((a p)^2)⁻¹ := by
    convert hU 2 using 1
    norm_num
  have hv1 : |p.2|^(-1:ℝ) = ((b p)^2)⁻¹ := by
    convert hV 2 using 1
    norm_num
  have hv2 : |p.2|^(-2:ℝ) = ((b p)^4)⁻¹ := by
    convert hV 4 using 1
    norm_num
  have hU1 := hU 1
  have hU3 := hU 3
  have hV1 := hV 1
  have hV3 := hV 3
  have hV5 := hV 5
  have hP1 := garfEight_productPower hp 1
  have hP3 := garfEight_productPower hp 3
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one] at hU1 hU3 hV1 hV3 hV5 hP1 hP3
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := garfEight_formulaBounds c hp
  have hf := (garfExact_phi_jet c hp).partials hp
  have hL := (garfExact_log_jet c hp).partials hp
  have hs := garfExact_second c hp
  have ht := garfExact_scalar_jets c hp
  have he : (fun q => Real.log (lapse c q)) = logLapse c := by
    funext q
    simp [lapse]
  unfold WeightedBounds
  rw [he, hf.1, hf.2, hs.1, hs.2.1, ht.2.2.2.1, ht.2.2.2.2,
    hL.2, hs.2.2.2, hu1, hv1, hv2, hU1, hU3, hV1, hV3, hV5, hP1, hP3]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [div_eq_mul_inv] using (le_div_iff₀ (sq_pos_of_pos ha)).2 h1
  · simpa only [div_eq_mul_inv] using (le_div_iff₀ (mul_pos ha hb)).2 h2
  · simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
      (le_div_iff₀ (show 0 < (a p)^3*b p by positivity)).2 h3
  · simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
      (le_div_iff₀ (show 0 < a p*(b p)^3 by positivity)).2 h4
  · simpa only [div_eq_mul_inv] using
      (le_div_iff₀ (show 0 < (a p)^3*(b p)^3 by positivity)).2 h5
  · simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
      (le_div_iff₀ (show 0 < a p*(b p)^5 by positivity)).2 h6
  · simpa only [div_eq_mul_inv] using (le_div_iff₀ (sq_pos_of_pos hb)).2 h7
  · simpa only [div_eq_mul_inv] using
      (le_div_iff₀ (show 0 < (b p)^4 by positivity)).2 h8

/-- Graph node GARF-EIGHT (GARF-CLOSE L49-L57): increasing either displayed
coefficient preserves the same eight estimates, without changing the derivatives. -/
theorem garfEight_boundsMono {c C S C' S' : ℝ} {p : ℝ × ℝ}
    (h : WeightedBounds c C S p) (hC : C ≤ C') (hS : S ≤ S') :
    WeightedBounds c C' S' p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_,h4.trans ?_,h5.trans ?_,
    h6.trans ?_,h7.trans ?_,h8.trans ?_⟩ <;> gcongr

/-- Graph node GARF-EIGHT (GARF-CLOSE L49-L57): one pair M,M² works
simultaneously for every |c|≤M and every point in D0. -/
theorem garfEight_uniformBounds (M : ℝ) (hM : 0 ≤ M) :
    ∀ c : ℝ, |c| ≤ M → ∀ p ∈ D0, WeightedBounds c M (M^2) p := by
  intro c hc p hp
  apply garfEight_boundsMono (garfEight_weightedBounds c hp) hc
  nlinarith [sq_abs c, mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ M+|c| by positivity)]

/-- Graph node GARF-EIGHT (GARF-CLOSE L49-L57): the source's constant one
is uniform on the entire closed parameter range |c|≤1. -/
theorem garfEight_unitBounds (c : ℝ) (hc : |c| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ D0) :
    WeightedBounds c 1 1 p := by
  simpa using garfEight_uniformBounds 1 (by norm_num) c hc p hp

/-- Graph node GARF-EIGHT (arXiv v1 L.1084-1086; GARF-CLOSE L49-L57): the eight
source inequalities with a single constant one, uniformly for |c|≤1. -/
theorem garfEight_sourceBounds (c : ℝ) (hc : |c| ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialU D0 (phi c) p| ≤ |p.1|^(-1:ℝ) ∧
    |partialV D0 (phi c) p| ≤ |p.1*p.2|^(-(1:ℝ)/2) ∧
    |partialU D0 (partialV D0 (phi c)) p| ≤
      |p.1|^(-(3:ℝ)/2) * |p.2|^(-(1:ℝ)/2) ∧
    |partialV D0 (partialV D0 (phi c)) p| ≤
      |p.1|^(-(1:ℝ)/2) * |p.2|^(-(3:ℝ)/2) ∧
    |partialU D0 (partialV D0 (partialV D0 (phi c))) p| ≤
      |p.1*p.2|^(-(3:ℝ)/2) ∧
    |partialV D0 (partialV D0 (partialV D0 (phi c))) p| ≤
      |p.1|^(-(1:ℝ)/2) * |p.2|^(-(5:ℝ)/2) ∧
    |partialV D0 (fun q => Real.log (lapse c q)) p| ≤ |p.2|^(-1:ℝ) ∧
    |partialV D0 (partialV D0 (fun q => Real.log (lapse c q))) p| ≤ |p.2|^(-2:ℝ) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := garfEight_unitBounds c hc hp
  simp only [one_mul] at h1 h2 h7 h8
  refine ⟨h1,h2,?_,?_,?_,?_,h7,h8⟩
  · nlinarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) (-(3:ℝ)/2))
      (Real.rpow_nonneg (abs_nonneg p.2) (-(1:ℝ)/2))]
  · nlinarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) (-(1:ℝ)/2))
      (Real.rpow_nonneg (abs_nonneg p.2) (-(3:ℝ)/2))]
  · nlinarith [Real.rpow_nonneg (abs_nonneg (p.1*p.2)) (-(3:ℝ)/2)]
  · nlinarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) (-(1:ℝ)/2))
      (Real.rpow_nonneg (abs_nonneg p.2) (-(5:ℝ)/2))]

end CriticalCollapse.GarfEight
