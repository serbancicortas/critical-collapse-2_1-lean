module

public import CriticalCollapse.Proofs.GarfEight.Explicit
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set GarfExact DoubleNull

/-- Graph node GARF-EXACT (GARF-CLOSE L146): the frozen and explicit domains agree. -/
theorem domain_eq : garfinkleDomain = D0 := rfl

/-- Graph node GARF-EXACT (arXiv v1 L.1056-1057): the two affine radius definitions agree. -/
theorem radius_eq : garfinkleR = radius := rfl

/-- Graph node GARF-EXACT (GARF-CLOSE L153-L156): the similarity square root is b/a. -/
theorem sqrt_ratio {p : ℝ × ℝ} (hp : p ∈ D0) : Real.sqrt (p.2 / p.1) = b p / a p := by
  obtain ⟨ha, hb, ha2, hb2⟩ := garfExact_roots hp
  have he : p.2 / p.1 = (b p / a p)^2 := by
    rw [div_pow, ha2, hb2]
    exact neg_div_neg_eq _ _ |>.symm
  rw [he, Real.sqrt_sq (by positivity)]

/-- Graph node GARF-EXACT (GARF-CLOSE L153-L156; arXiv v1 L.1071-1072): the frozen
scalar formula agrees on D0 with the positive-root formula, including Gamma. -/
theorem phi_eq (c : ℝ) : EqOn (garfinklePhi c) (phi c) D0 := by
  intro p hp
  obtain ⟨ha, hb, ha2, -⟩ := garfExact_roots hp
  have hsum : 0 < (a p + b p) / 2 := by positivity
  have harg : 1 / 2 * (1 + b p / a p) = ((a p + b p) / 2) / a p := by
    field_simp
  have hlog : Real.log (-p.1) = 2 * Real.log (a p) := by
    rw [← ha2, Real.log_pow]
    norm_num
  unfold garfinklePhi phi
  rw [sqrt_ratio hp, harg, Real.log_div (ne_of_gt hsum) (ne_of_gt ha), hlog]
  ring

/-- Graph node GARF-EXACT (GARF-CLOSE L153-L156; arXiv v1 L.1076-1077): the frozen
squared lapse agrees on D0 with the explicit positive lapse. -/
theorem lapse_eq (c : ℝ) : EqOn (garfinkleOmega2 c) (lapse c) D0 := by
  intro p hp
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hv : partialV garfinkleDomain garfinkleR p = 1/2 :=
    (garfExact_radius_jet p).partials hp |>.2
  have hbase : (1 + b p / a p)^2 / (4 * (b p / a p)) = base p := by
    unfold base
    field_simp
  unfold garfinkleOmega2 garfinkleGamma
  rw [hv, sqrt_ratio hp, hbase, ← garfExact_lapse_power c hp]
  ring

/-- Graph node GARF-EXACT: equality on a domain preserves its u partial. -/
theorem eqOn_partialU {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (partialU D f) (partialU D g) D := fun _ hp => partialU_congr h hp

/-- Graph node GARF-EXACT: equality on a domain preserves its v partial. -/
theorem eqOn_partialV {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (partialV D f) (partialV D g) D := fun _ hp => partialV_congr h hp

/-- Graph node GARF-EXACT: all solution clauses transfer under field equality
on the same domain; no regularity outside the domain is needed. -/
theorem solution_congr {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Q R F Q' R' F' : ℝ × ℝ → ℝ} (hQ : EqOn Q Q' D)
    (hR : EqOn R R' D) (hF : EqOn F F' D)
    (h : IsDoubleNullSolution k Λ D Q' R' F') : IsDoubleNullSolution k Λ D Q R F := by
  obtain ⟨hk, hD, hQc, hRc, hFc, hpos, heq⟩ := h
  refine ⟨hk, hD, hQc.congr hQ, hRc.congr hR, hFc.congr hF, ?_, ?_⟩
  · intro p hp
    rw [hQ hp]
    exact hpos p hp
  · intro p hp
    have hL : EqOn (fun q => Real.log (Q q)) (fun q => Real.log (Q' q)) D :=
      fun q hq => congrArg Real.log (hQ hq)
    have hRu : EqOn (fun q => (Q q)⁻¹ * partialU D R q)
        (fun q => (Q' q)⁻¹ * partialU D R' q) D := by
      intro q hq
      dsimp only
      rw [hQ hq, eqOn_partialU hR hq]
    have hRv : EqOn (fun q => (Q q)⁻¹ * partialV D R q)
        (fun q => (Q' q)⁻¹ * partialV D R' q) D := by
      intro q hq
      dsimp only
      rw [hQ hq, eqOn_partialV hR hq]
    rw [hQ hp, hR hp, eqOn_partialU hR hp, eqOn_partialV hR hp,
      eqOn_partialU hF hp, eqOn_partialV hF hp,
      eqOn_partialU (eqOn_partialV hF) hp, eqOn_partialU (eqOn_partialV hR) hp,
      eqOn_partialU (eqOn_partialV hL) hp, eqOn_partialU hRu hp, eqOn_partialV hRv hp]
    exact heq p hp

end CriticalCollapse.GarfProv
