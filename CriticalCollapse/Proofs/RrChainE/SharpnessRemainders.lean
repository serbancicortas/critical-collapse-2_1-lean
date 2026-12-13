module

public import CriticalCollapse.Proofs.RrChainE.SharpnessPoints

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Elem Rrx294
open scoped Topology

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): at the minimum of the fixed cone
radius and the polynomial test scale, every positive power of the
exponential corner radius is absorbed even after division by any fixed
power of the test radius and by epsilon squared. -/
theorem rrF1FA_cornerRemainder {uIn delta q b h : ℝ}
    (hu : uIn < 0) (hd : 0 < delta) (hq : 0 < q) (hb : 0 < b) (hh : 0 ≤ h) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0,
      |uEps eps|^b ≤ eps^2*(min |uIn| ((delta*eps)^(1/q)))^h := by
  let p : ℝ := 2+h/q
  let A : ℝ := min (|uIn|^h) (delta^(h/q))
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hA : 0 < A := lt_min (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
    (Real.rpow_pos_of_pos hd _)
  have hb' : 0 < b/(p+1) := by positivity
  filter_upwards [bn01_rpow_le_eps hb', Ioo_mem_nhdsGT (lt_min hA one_pos)] with e hpow he
  have hpow' : |uEps e|^b ≤ e^(p+1) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpow
      (by positivity : 0 ≤ p+1)
    rwa [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ (by positivity)] at h
  have hep : 0 < e^p := Real.rpow_pos_of_pos he.1 _
  have hfactor : e^(p+1) ≤ A*e^p := by
    rw [Real.rpow_add he.1, Real.rpow_one, mul_comm (e^p) e]
    exact mul_le_mul_of_nonneg_right (he.2.le.trans (min_le_left _ _)) hep.le
  have heSmall : e ≤ 1 := he.2.le.trans (min_le_right _ _)
  have hroot : 0 ≤ (delta*e)^(1/q) := Real.rpow_nonneg (mul_nonneg hd.le he.1.le) _
  by_cases hle : |uIn| ≤ (delta*e)^(1/q)
  · rw [min_eq_left hle]
    have hePower : e^p ≤ e^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge he.1 heSmall (by exact le_add_of_nonneg_right (div_nonneg hh hq.le))
    calc
      |uEps e|^b ≤ A*e^p := hpow'.trans hfactor
      _ ≤ |uIn|^h*e^2 := mul_le_mul (min_le_left _ _) hePower hep.le
        (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := mul_comm _ _
  · rw [min_eq_right (le_of_not_ge hle), ← Real.rpow_mul (mul_nonneg hd.le he.1.le),
      show 1/q*h = h/q by ring, Real.mul_rpow hd.le he.1.le]
    calc
      |uEps e|^b ≤ A*e^p := hpow'.trans hfactor
      _ ≤ delta^(h/q)*e^p := mul_le_mul_of_nonneg_right (min_le_right _ _) hep.le
      _ = _ := by rw [show p = 2+h/q by rfl, Real.rpow_add he.1]; norm_num; ring

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): the absolute anomaly lower bound
with both the polynomial and exponential corner remainders present.
The same inequality applies to the mixed radius and weighted scalar
jets, even when the first jet has negative sign. -/
theorem rrF1FA_ratioWithRemainder {U q h eps delta k b C jet good h1 first T : ℝ}
    (hU : 0 < U) (hd : 0 < delta) (he : 0 < eps) (heδ : eps ≤ delta)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hC : 0 ≤ C) (hT0 : 0 ≤ T)
    (hδ : 6*C*delta ≤ k*b)
    (hscale : U^q ≤ delta*eps) (hcorner : T ≤ eps^2*U^h)
    (hjet : jet = good+h1*first) (hh : k*eps ≤ h1)
    (hfirst : b*U^h ≤ |first|)
    (hgood : |good| ≤ C*(U^(h+q)+eps^2*U^h+T)) :
    (k*b/2)*eps*U^h ≤ |jet| ∧
    k*b/(6*delta) ≤ |jet|/(U^(h+q)+eps^2*U^h+T) := by
  let W := U^(h+q)+eps^2*U^h+T
  have hUh := Real.rpow_pos_of_pos hU h
  have hW : 0 < W := by
    dsimp [W]
    positivity
  have he2 : eps^2 ≤ delta*eps := by nlinarith [mul_le_mul_of_nonneg_right heδ he.le]
  have hWupper : W ≤ 3*delta*eps*U^h := by
    dsimp [W]
    rw [Real.rpow_add hU]
    have hbulk := mul_le_mul_of_nonneg_left hscale hUh.le
    have hcut := mul_le_mul_of_nonneg_right he2 hUh.le
    linarith only [hbulk, hcut, hcorner]
  have hterm : k*eps*(b*U^h) ≤ |h1*first| := by
    rw [abs_mul, abs_of_nonneg ((mul_nonneg hk he.le).trans hh)]
    exact mul_le_mul hh hfirst (mul_nonneg hb hUh.le) ((mul_nonneg hk he.le).trans hh)
  have hgood' : |good| ≤ (k*b/2)*eps*U^h := calc
    |good| ≤ C*W := hgood
    _ ≤ C*(3*delta*eps*U^h) := mul_le_mul_of_nonneg_left hWupper hC
    _ ≤ (k*b/2)*eps*U^h := by
      linarith only [mul_le_mul_of_nonneg_right hδ (mul_nonneg he.le hUh.le)]
  have htriangle : |h1*first| ≤ |jet|+|good| := by
    have hsum : h1*first = jet + -good := by linarith only [hjet]
    rw [hsum]
    simpa only [abs_neg] using abs_add_le jet (-good)
  have hlo : (k*b/2)*eps*U^h ≤ |jet| := by linarith only [hterm, htriangle, hgood']
  refine ⟨hlo,(le_div_iff₀ hW).mpr ?_⟩
  have hratio : 0 ≤ k*b/(6*delta) := by positivity
  calc
    (k*b/(6*delta))*W ≤ (k*b/(6*delta))*(3*delta*eps*U^h) :=
      mul_le_mul_of_nonneg_left hWupper hratio
    _ = (k*b/2)*eps*U^h := by field_simp; ring
    _ ≤ |jet| := hlo

end CriticalCollapse.RrChainE
